module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14725.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Dyck Language and Exact Grammar Equivalence for `K_k` (Section 4, `main.tex:1042-1060`)

This module defines the Dyck language `D` over `{c, d}` and the family of languages `K_k` from
Section 4 (`main.tex:1045-1060`) of Dassow and Truthe (`arXiv:2208.14725`), and proves their
exact grammar characterizations:

- `dyckGrammar`, `dyckLang`, `IsDyckBalanced`, `mem_dyckLang_iff`: the internal contextual
  grammar `({c, d}, {({c, d}^*, {([c], [d])})}, {[]})` generates exactly the balanced Dyck words.
- `langICKkPrime`, `langICKkDoublePrime`, `InsertDyck`, `langICKk`: formal definitions of
  `K_k'`, `K_k''`, and `K_k`.
- `selSufKk`, `grammarKk`, `langICKk_eq_intLanguage`: exact equality `K_k = intLanguage (G_k)`
  with the suffix-closed internal contextual grammar `G_k` from `main.tex:1059`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-! ## Dyck Language `D` over `{c, d}` (`main.tex:1045`) -/

/-- The internal contextual grammar `({c, d}, {({c, d}^*, {([c], [d])})}, {[]})` (`main.tex:1045`)
generating the Dyck language over `{c, d}`. -/
noncomputable def dyckGrammar (c d : α) : ContextualGrammar α :=
  let := Classical.decEq α
  ⟨{c, d}, [⟨alphabetStar ({c, d} : Finset α), [([c], [d])]⟩], [[]]⟩

/-- The Dyck language `D` over `{c, d}` (`main.tex:1045-1046`). -/
noncomputable def dyckLang (c d : α) : Language α :=
  intLanguage (dyckGrammar c d)

/-- Balanced-word predicate over `{c, d}`: all letters lie in `{c, d}`, `#c = #d`, and every
prefix has `#d ≤ #c`. -/
def IsDyckBalanced (c d : α) (w : List α) : Prop :=
  let := Classical.decEq α
  w ∈ alphabetStar ({c, d} : Finset α) ∧
  w.count c = w.count d ∧
  ∀ i : ℕ, i ≤ w.length → (w.take i).count d ≤ (w.take i).count c

/-- Any predicate closed under inserting `[c, d]` anywhere is closed under inserting any balanced
Dyck word anywhere. -/
private theorem dyck_insert_closed {c d : α} (hcd : c ≠ d)
    {P : List α → Prop}
    (hstep : ∀ u v : List α, P (u ++ v) → P (u ++ [c, d] ++ v))
    {u v z : List α} (huv : P (u ++ v)) (hz : IsDyckBalanced c d z) :
    P (u ++ z ++ v) := by
  let := Classical.decEq α
  suffices ∀ n : ℕ, ∀ u v z : List α, z.length = n → P (u ++ v) →
      IsDyckBalanced c d z → P (u ++ z ++ v) from
    this z.length u v z rfl huv hz
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v z hlen huv hzB
    cases z with
    | nil => simpa using huv
    | cons x xs =>
      rcases hzB with ⟨hzU, hcnt, hpref⟩
      have hd_pos : 0 < (x :: xs).count d := by
        have hxU := mem_alphabetStar.mp hzU x List.mem_cons_self
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
        rcases hxU with hxc | hxd
        · have : 0 < (x :: xs).count c := by rw [hxc]; simp
          omega
        · have hp1 := hpref 1 (by simp)
          rw [hxd] at hp1
          simp [hcd.symm] at hp1
      have hexD : ∃ j : ℕ, ∃ hj : j < (x :: xs).length, (x :: xs)[j]'hj = d :=
        List.mem_iff_getElem.mp (List.count_pos_iff.mp hd_pos)
      let j := Nat.find hexD
      have hj_spec := Nat.find_spec hexD
      change ∃ hj : j < (x :: xs).length, (x :: xs)[j]'hj = d at hj_spec
      obtain ⟨hj, hjd⟩ := hj_spec
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have hx_eq : x = d := by
          have := hjd
          simp only [hj0, List.getElem_cons_zero] at this
          exact this
        have hp1 := hpref 1 (by simp)
        rw [hx_eq] at hp1
        simp [hcd.symm] at hp1
      have hprev_c : (x :: xs)[j - 1]'(by omega) = c := by
        have hne : (x :: xs)[j - 1]'(by omega) ≠ d := fun h ↦
          Nat.find_min hexD (show j - 1 < j by omega) ⟨by omega, h⟩
        have hm := mem_alphabetStar.mp hzU _
          (List.getElem_mem (by omega : j - 1 < (x :: xs).length))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact h
        · exact False.elim (hne h)
      let z1 := (x :: xs).take (j - 1)
      let z3 := (x :: xs).drop (j + 1)
      have hz1_len : z1.length = j - 1 := by
        simp only [z1, List.length_take, List.length_cons] at hj ⊢; omega
      have hz_split : x :: xs = z1 ++ [c, d] ++ z3 := by
        apply List.ext_getElem
        · simp only [z1, z3, List.length_append, List.length_take, List.length_drop,
            List.length_cons, List.length_nil] at hj ⊢
          omega
        · intro i hi1 _
          by_cases h1 : i < j - 1
          · rw [List.getElem_append_left (by simp [hz1_len]; omega),
              List.getElem_append_left (by omega), List.getElem_take]
          · by_cases h2 : i = j - 1
            · rw [List.getElem_append_left (by simp [hz1_len]; omega),
                List.getElem_append_right (by omega)]
              have h0 : i - z1.length = 0 := by omega
              simp only [h0, List.getElem_cons_zero]
              simpa [h2] using hprev_c
            · by_cases h3 : i = j
              · rw [List.getElem_append_left (by simp [hz1_len]; omega),
                  List.getElem_append_right (by omega)]
                have h1' : i - z1.length = 1 := by omega
                simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
                simpa [h3] using hjd
              · rw [List.getElem_append_right (by simp [hz1_len]; omega), List.getElem_drop]
                congr 1; simp only [List.length_append, hz1_len, List.length_cons,
                  List.length_nil]; omega
      have hshort_bal : IsDyckBalanced c d (z1 ++ z3) := by
        refine ⟨append_mem_alphabetStar.mpr ⟨mem_alphabetStar.mpr (fun q hq ↦
            mem_alphabetStar.mp hzU q (List.mem_of_mem_take hq)),
          mem_alphabetStar.mpr (fun q hq ↦
            mem_alphabetStar.mp hzU q (List.mem_of_mem_drop hq))⟩, ?_, ?_⟩
        · have h1c := congrArg (List.count c) hz_split
          have h1d := congrArg (List.count d) hz_split
          simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
            beq_iff_eq, hcd, hcd.symm, ↓reduceIte] at h1c h1d ⊢
          have hcc := congrArg (List.count c) (rfl : x :: xs = x :: xs)
          simp only [List.count_cons, beq_iff_eq] at hcnt
          omega
        · intro i hi
          by_cases h1 : i ≤ j - 1
          · rw [List.take_append_of_le_length (by omega), List.take_take, min_eq_left h1]
            exact hpref i (by omega)
          · have hlenEq := congrArg List.length hz_split
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenEq hi
            have hp := hpref (i + 2) (by
              simp only [List.length_cons] at hlenEq ⊢; omega)
            have ht1 : (x :: xs).take (i + 2) = z1 ++ [c, d] ++ z3.take (i - (j - 1)) := by
              rw [hz_split, List.append_assoc z1, List.take_append,
                List.take_of_length_le (by omega), List.take_append,
                List.take_of_length_le (by simp [hz1_len]; omega), hz1_len]
              simp only [List.length_cons, List.length_nil, List.append_assoc]
              congr 3; omega
            rw [ht1] at hp
            rw [List.take_append, List.take_of_length_le (by omega), hz1_len]
            simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
              beq_iff_eq, hcd, hcd.symm, ↓reduceIte] at hp ⊢
            omega
      have hlen_s : (z1 ++ z3).length < n := by
        have hlenEq := congrArg List.length hz_split
        simp only [List.length_append, List.length_cons, List.length_nil] at hlenEq hlen ⊢
        omega
      have hmem_s := ih _ hlen_s u v (z1 ++ z3) rfl huv hshort_bal
      have hmid : P ((u ++ z1) ++ [c, d] ++ (z3 ++ v)) :=
        hstep (u ++ z1) (z3 ++ v) (by simpa [List.append_assoc] using hmem_s)
      rw [hz_split]
      simpa [List.append_assoc] using hmid

theorem mem_dyckLang_iff {c d : α} (hcd : c ≠ d) {w : List α} :
    w ∈ dyckLang c d ↔ IsDyckBalanced c d w := by
  let := Classical.decEq α
  constructor
  · intro hw
    revert hw
    apply intLanguage_induction
    · intro x hx
      simp only [dyckGrammar, List.mem_singleton] at hx; subst hx
      exact ⟨nil_mem_alphabetStar _, rfl, fun i _ ↦ by simp⟩
    · intro x y _ hxB hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, rfl⟩
      simp only [dyckGrammar, List.mem_singleton] at hp; subst hp
      simp only [List.mem_singleton] at hctx; subst hctx
      rcases hxB with ⟨hxU, hcnt, hpref⟩
      rw [hxEq] at hxU
      have h12 := append_mem_alphabetStar.mp hxU
      have h1 := append_mem_alphabetStar.mp h12.1
      have hcU : [c] ∈ alphabetStar ({c, d} : Finset α) :=
        mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; simp [hz])
      have hdU : [d] ∈ alphabetStar ({c, d} : Finset α) :=
        mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; simp [hz])
      refine ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
          ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨h1.1, hcU⟩, h1.2⟩, hdU⟩,
          h12.2⟩, ?_, ?_⟩
      · have h1c := congrArg (List.count c) hxEq
        have h1d := congrArg (List.count d) hxEq
        simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
          hcd, hcd.symm, ↓reduceIte] at h1c h1d ⊢
        omega
      · intro i hi
        have htake_app : ∀ (u v : List α) (n : ℕ) (z : α),
            ((u ++ v).take n).count z = (u.take n).count z + (v.take (n - u.length)).count z := by
          intro u v n z; rw [List.take_append, List.count_append]
        have hsing : ∀ (u z : α) (n : ℕ),
            (([u] : List α).take n).count z = if 1 ≤ n ∧ u = z then 1 else 0 := by
          intro u z n
          cases n with
          | zero => simp
          | succ n' => by_cases h : u = z <;> simp [h]
        have hx_take : ∀ j : ℕ, j ≤ x.length →
            (x1.take j).count d + (x2.take (j - x1.length)).count d +
              (x3.take (j - (x1.length + x2.length))).count d ≤
            (x1.take j).count c + (x2.take (j - x1.length)).count c +
              (x3.take (j - (x1.length + x2.length))).count c := by
          intro j hj
          have hp := hpref j hj
          rw [hxEq, htake_app, htake_app, htake_app, htake_app] at hp
          simp only [List.length_append] at hp
          exact hp
        have hlenX : x.length = x1.length + x2.length + x3.length := by
          rw [hxEq]; simp [List.length_append, Nat.add_assoc]
        repeat rw [htake_app]
        simp only [hsing, List.length_append, List.length_singleton, hcd, hcd.symm,
          and_false, and_true, ↓reduceIte]
        by_cases h1i : i ≤ x1.length
        · have hle := hx_take i (by omega)
          have hsub1 : i - x1.length = 0 := by omega
          have hsub2 : i - (x1.length + x2.length) = 0 := by omega
          have hsub3 : i - (x1.length + 1) = 0 := by omega
          have hsub4 : i - (x1.length + 1 + x2.length) = 0 := by omega
          have hsub5 : i - (x1.length + 1 + x2.length + 1) = 0 := by omega
          simp only [hsub1, hsub2, hsub3, hsub4, hsub5, List.take_zero, List.count_nil,
            Nat.add_zero] at hle ⊢
          split_ifs <;> omega
        · by_cases h2i : i ≤ x1.length + 1 + x2.length
          · have hle := hx_take (i - 1) (by omega)
            have h1t : x1.take i = x1 := List.take_of_length_le (by omega)
            have h1t' : x1.take (i - 1) = x1 := List.take_of_length_le (by omega)
            have hsub1 : i - 1 - x1.length = i - (x1.length + 1) := by omega
            have hsub2 : i - 1 - (x1.length + x2.length) = 0 := by omega
            have hsub3 : i - (x1.length + 1 + x2.length) = 0 := by omega
            have hsub4 : i - (x1.length + 1 + x2.length + 1) = 0 := by omega
            rw [h1t, hsub3, hsub4]
            rw [h1t', hsub1, hsub2] at hle
            simp only [List.take_zero, List.count_nil, Nat.add_zero] at hle ⊢
            split_ifs <;> omega
          · have hle := hx_take (i - 2) (by
              simp only [List.length_append, List.length_singleton] at hi; omega)
            have h1t : x1.take i = x1 := List.take_of_length_le (by omega)
            have h1t' : x1.take (i - 2) = x1 := List.take_of_length_le (by omega)
            have h2t : x2.take (i - (x1.length + 1)) = x2 := List.take_of_length_le (by omega)
            have h2t' : x2.take (i - 2 - x1.length) = x2 := List.take_of_length_le (by omega)
            have hsub : i - 2 - (x1.length + x2.length) = i - (x1.length + 1 + x2.length + 1) := by
              omega
            rw [h1t, h2t]
            rw [h1t', h2t', hsub] at hle
            split_ifs <;> omega
  · intro hB
    have h0 : ([] : List α) ++ [] ∈ dyckLang c d := axiom_mem_intLanguage (by simp [dyckGrammar])
    have hres := dyck_insert_closed hcd (P := fun z ↦ z ∈ dyckLang c d)
      (fun u v huv ↦ intStep_mem_intLanguage huv (intStep_iff.mpr ⟨u, [], v, by simp,
        ⟨alphabetStar ({c, d} : Finset α), [([c], [d])]⟩, by simp [dyckGrammar],
        nil_mem_alphabetStar _, ([c], [d]), by simp, by simp [List.append_assoc]⟩))
      h0 hB
    simpa using hres

/-! ## The Languages `K_k'`, `K_k''`, `K_k` and Grammar `G_k` (`main.tex:1049-1059`) -/

/-- `K_k'` (`main.tex:1049`): words `c^{m_0} a c^{m_1} a ... c^{m_k} a c^{m_{k+1}} b d^{∑ m_i}`. -/
def langICKkPrime (a b c d : α) (k : ℕ) : Language α :=
  {w : List α | ∃ m : Fin (k + 2) → ℕ,
    w = ((List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (m i.castSucc) ++ [a]) ++
      wordPow [c] (m (Fin.last (k + 1))) ++ [b] ++ wordPow [d] (∑ i : Fin (k + 2), m i)}

/-- `K_k'' = K_k' ∪ {c^k a^{2k - 1}} K_k' {d^k}` (`main.tex:1050`). -/
def langICKkDoublePrime (a b c d : α) (k : ℕ) : Language α :=
  {w : List α | w ∈ langICKkPrime a b c d k ∨
    ∃ u ∈ langICKkPrime a b c d k,
      w = wordPow [c] k ++ wordPow [a] (2 * k - 1) ++ u ++ wordPow [d] k}

/-- Inductive closure of a language `L` under inserting words of `dyckLang c d` at any positions
(`main.tex:1052`). -/
inductive InsertDyck (c d : α) (L : Language α) : List α → Prop
  | base {w : List α} : w ∈ L → InsertDyck c d L w
  | insert {u v z : List α} : InsertDyck c d L (u ++ v) → z ∈ dyckLang c d →
      InsertDyck c d L (u ++ z ++ v)

/-- The language `K_k` (`main.tex:1052`) obtained from `K_k''` by inserting words of `D`. -/
def langICKk (a b c d : α) (k : ℕ) : Language α :=
  {w : List α | InsertDyck c d (langICKkDoublePrime a b c d k) w}

/-- The suffix-closed selection language `{a^r b | 0 ≤ r ≤ k + 1} ∪ {[]}` (`main.tex:1059`). -/
def selSufKk (a b : α) (k : ℕ) : Language α :=
  {w : List α | w = [] ∨ ∃ r : ℕ, r ≤ k + 1 ∧ w = wordPow [a] r ++ [b]}

/-- The internal contextual grammar `G_k` from `main.tex:1059`. -/
noncomputable def grammarKk (a b c d : α) (k : ℕ) : ContextualGrammar α :=
  let := Classical.decEq α
  ⟨{a, b, c, d}, [⟨selSufKk a b k, [([c], [d])]⟩],
    [wordPow [a] (k + 1) ++ [b],
     wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k]⟩

/-- Membership characterization for `selSufKk`. -/
theorem mem_selSufKk_iff {a b : α} {k : ℕ} {w : List α} :
    w ∈ selSufKk a b k ↔ w = [] ∨ ∃ r : ℕ, r ≤ k + 1 ∧ w = wordPow [a] r ++ [b] := Iff.rfl

/-- Alphabet membership for `grammarKk`. -/
theorem mem_grammarKk_alphabet {a b c d x : α} {k : ℕ} :
    x ∈ (grammarKk a b c d k).alphabet ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  classical
  simp [grammarKk]

/-- Rules of `grammarKk`. -/
theorem grammarKk_rules (a b c d : α) (k : ℕ) :
    (grammarKk a b c d k).rules = [⟨selSufKk a b k, [([c], [d])]⟩] := by
  simp [grammarKk]

/-- Axioms of `grammarKk`. -/
theorem grammarKk_axioms (a b c d : α) (k : ℕ) :
    (grammarKk a b c d k).axioms =
      [wordPow [a] (k + 1) ++ [b],
       wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k] := by
  simp [grammarKk]

private theorem finRange_zero_eq {a c : α} (n : ℕ) :
    ((List.finRange n).flatMap fun (_ : Fin n) ↦ wordPow [c] 0 ++ [a]) = wordPow [a] n := by
  induction n with
  | zero => simp [wordPow_zero]
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map]
    rw [ih, wordPow_zero, List.nil_append, wordPow_succ_right]

private theorem finRange_split {β : Type*} (n : ℕ) (f : Fin n → List β) (r : ℕ) (hr : r ≤ n) :
    (List.finRange n).flatMap f =
      ((List.finRange (n - r)).flatMap fun i ↦ f ⟨i.1, by omega⟩) ++
      ((List.finRange r).flatMap fun i ↦ f ⟨n - r + i.1, by omega⟩) := by
  have htake : (List.finRange n).take (n - r) =
      (List.finRange (n - r)).map (fun i : Fin (n - r) ↦ (⟨i.1, by omega⟩ : Fin n)) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_finRange, List.length_map]; omega
    · intro i _ _; simp
  have hdrop : (List.finRange n).drop (n - r) =
      (List.finRange r).map (fun i : Fin r ↦ (⟨n - r + i.1, by omega⟩ : Fin n)) := by
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_finRange, List.length_map]; omega
    · intro i _ _; simp
  conv_lhs => rw [← List.take_append_drop (n - r) (List.finRange n)]
  rw [List.flatMap_append, htake, hdrop, List.flatMap_map, List.flatMap_map]

private theorem flatMap_tail_zero {a c : α} {k r : ℕ} (hr : r ≤ k + 1)
    (f : Fin (k + 2) → ℕ) (hf0 : ∀ t : Fin (k + 2), k + 1 - r < t.1 → f t = 0) :
    ((List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (f i.castSucc) ++ [a]) ++
      wordPow [c] (f (Fin.last (k + 1))) =
    ((List.finRange (k + 1 - r)).flatMap fun i ↦
      wordPow [c] (f (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) ++
      wordPow [c] (f ⟨k + 1 - r, by omega⟩) ++ wordPow [a] r := by
  rw [finRange_split (k + 1) (fun i ↦ wordPow [c] (f i.castSucc) ++ [a]) r hr]
  by_cases hr0 : r = 0
  · subst hr0
    have hlast : (⟨k + 1 - 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
    rw [hlast]; simp [wordPow_zero]
  · have hflast : f (Fin.last (k + 1)) = 0 := hf0 (Fin.last (k + 1)) (by simp; omega)
    rw [hflast, wordPow_zero, List.append_nil]
    have hfin : List.finRange r = ⟨0, by omega⟩ :: (List.finRange (r - 1)).map
        (fun i : Fin (r - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin r)) := by
      apply List.ext_getElem
      · simp only [List.length_finRange, List.length_cons, List.length_map]; omega
      · intro i _ _
        cases i with
        | zero => simp
        | succ _ => simp
    rw [hfin, List.flatMap_cons, List.flatMap_map]
    have htail : ((List.finRange (r - 1)).flatMap fun x ↦
        wordPow [c] (f (⟨k + 1 - r + (x.1 + 1), by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) =
        wordPow [a] (r - 1) := by
      have hcongr : ((List.finRange (r - 1)).flatMap fun x ↦
          wordPow [c] (f (⟨k + 1 - r + (x.1 + 1), by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) =
          ((List.finRange (r - 1)).flatMap fun _ ↦ wordPow [c] 0 ++ [a]) := by
        apply List.flatMap_congr; intro x _
        rw [hf0 _ (show k + 1 - r < (⟨k + 1 - r + (x.1 + 1), by omega⟩ : Fin (k + 1)).castSucc.1 by
          simp)]
      rw [hcongr, finRange_zero_eq]
    rw [htail]
    have hidx0 : (⟨k + 1 - r + 0, by omega⟩ : Fin (k + 1)).castSucc = ⟨k + 1 - r, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx0]
    have hpowA : [a] ++ wordPow [a] (r - 1) = wordPow [a] r := by
      rw [← wordPow_succ, show r - 1 + 1 = r by omega]
    simp only [List.append_assoc, hpowA]

/-- Applying the `a^r b` rule (`0 ≤ r ≤ k + 1`) to a word of `langICKkPrime` stays in
`langICKkPrime`. -/
private theorem step_arb_langICKkPrime {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hbd : b ≠ d) {k r : ℕ} (hr : r ≤ k + 1)
    {x1 x3 : List α} (hx : x1 ++ (wordPow [a] r ++ [b]) ++ x3 ∈ langICKkPrime a b c d k) :
    x1 ++ [c] ++ (wordPow [a] r ++ [b]) ++ [d] ++ x3 ∈ langICKkPrime a b c d k := by
  let := Classical.decEq α
  rcases hx with ⟨m, hmEq⟩
  let pref := (List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (m i.castSucc) ++ [a]
  change x1 ++ (wordPow [a] r ++ [b]) ++ x3 =
    pref ++ wordPow [c] (m (Fin.last (k + 1))) ++ [b] ++ wordPow [d] (∑ i : Fin (k + 2), m i)
    at hmEq
  let idx : Fin (k + 2) := ⟨k + 1 - r, by omega⟩
  let m' : Fin (k + 2) → ℕ := Function.update m idx (m idx + 1)
  have hcb_pref : pref.count b = 0 := by
    apply List.count_eq_zero.mpr; intro hb
    simp only [pref, List.mem_flatMap, List.mem_append, wordPow_singleton, List.mem_replicate,
      List.mem_singleton] at hb
    rcases hb with ⟨_, _, ⟨_, h⟩ | h⟩
    · exact hbc h
    · exact hab h.symm
  have hlen_b : (x1 ++ wordPow [a] r).length =
      (pref ++ wordPow [c] (m (Fin.last (k + 1)))).length := by
    have hget := congrArg (fun l ↦ l[(x1 ++ wordPow [a] r).length]?) hmEq
    have hL : (x1 ++ (wordPow [a] r ++ [b]) ++ x3)[(x1 ++ wordPow [a] r).length]? = some b := by
      have hrew : x1 ++ (wordPow [a] r ++ [b]) ++ x3 = (x1 ++ wordPow [a] r) ++ ([b] ++ x3) := by
        simp [List.append_assoc]
      rw [hrew, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [hL] at hget
    by_contra hne
    rcases Nat.lt_or_gt.mp hne with hlt | hgt
    · rw [List.getElem?_append_left (by
            simp only [List.length_append, List.length_singleton] at hlt ⊢; omega),
        List.getElem?_append_left (by
            simp only [List.length_append] at hlt ⊢; omega),
        List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      have hmem : b ∈ pref ++ wordPow [c] (m (Fin.last (k + 1))) := hget ▸ List.getElem_mem hlt
      rcases List.mem_append.mp hmem with h1 | h2
      · exact (List.count_eq_zero.mp hcb_pref) h1
      · simp only [wordPow_singleton, List.mem_replicate] at h2; exact hbc h2.2
    · rw [List.getElem?_append_right (by
            simp only [List.length_append, List.length_singleton] at hgt ⊢; omega),
        wordPow_singleton, List.getElem?_replicate] at hget
      split_ifs at hget
      exact hbd (Option.some.inj hget)
  have hpref_eq : x1 ++ wordPow [a] r = pref ++ wordPow [c] (m (Fin.last (k + 1))) := by
    have h1 := congrArg (List.take (x1 ++ wordPow [a] r).length) hmEq
    have hrew1 : x1 ++ (wordPow [a] r ++ [b]) ++ x3 = (x1 ++ wordPow [a] r) ++ ([b] ++ x3) := by
      simp [List.append_assoc]
    have hrew2 : pref ++ wordPow [c] (m (Fin.last (k + 1))) ++ [b] ++
        wordPow [d] (∑ i : Fin (k + 2), m i) =
        (pref ++ wordPow [c] (m (Fin.last (k + 1)))) ++
          ([b] ++ wordPow [d] (∑ i : Fin (k + 2), m i)) := by
      simp [List.append_assoc]
    rw [hrew1, hrew2, List.take_append_of_le_length (le_refl _), List.take_length,
      hlen_b, List.take_append_of_le_length (le_refl _), List.take_length] at h1
    exact h1
  have hx3_eq : x3 = wordPow [d] (∑ i : Fin (k + 2), m i) := by
    have h1 := congrArg (List.drop ((x1 ++ wordPow [a] r).length + 1)) hmEq
    have hL : (x1 ++ (wordPow [a] r ++ [b])).length = (x1 ++ wordPow [a] r).length + 1 := by
      simp [List.length_append, Nat.add_assoc]
    have hR : (pref ++ wordPow [c] (m (Fin.last (k + 1))) ++ [b]).length =
        (x1 ++ wordPow [a] r).length + 1 := by
      simp only [List.length_append, List.length_singleton] at hlen_b ⊢; omega
    rw [← hL, List.drop_left, hL, ← hR, List.drop_left] at h1
    exact h1
  have htail_zero : ∀ t : Fin (k + 2), k + 1 - r < t.1 → m t = 0 := by
    have hlast_a : ∀ (i : ℕ) (hi : i < r),
        (pref ++ wordPow [c] (m (Fin.last (k + 1))))[x1.length + i]'(by
          rw [← hpref_eq]; simp only [List.length_append, wordPow_singleton,
            List.length_replicate]; omega) = a := by
      intro i hi
      have hg := congrArg (fun l ↦ l[x1.length + i]?) hpref_eq
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        wordPow_singleton, List.getElem?_replicate,
        List.getElem?_eq_getElem (by
          rw [← hpref_eq]; simp only [List.length_append, wordPow_singleton,
            List.length_replicate]; omega)] at hg
      simp only [hi, ↓reduceIte, Option.some.injEq] at hg
      exact hg.symm
    intro t ht
    by_contra hne0
    have hpos : 1 ≤ m t := Nat.pos_of_ne_zero hne0
    by_cases ht_last : t.1 = k + 1
    · have htEq : t = Fin.last (k + 1) := Fin.ext ht_last
      subst htEq
      have hr1 : 1 ≤ r := by simp at ht; omega
      have hlenP := congrArg List.length hpref_eq
      simp only [List.length_append, wordPow_singleton, List.length_replicate] at hlenP
      have hwa := hlast_a (r - 1) (by omega)
      have hidx_eq : x1.length + (r - 1) =
          pref.length + (m (Fin.last (k + 1)) - 1) := by omega
      have hg : some a = (pref ++ wordPow [c] (m (Fin.last (k + 1))))[
          pref.length + (m (Fin.last (k + 1)) - 1)]? := by
        rw [← hidx_eq, List.getElem?_eq_getElem (by
          rw [← hpref_eq]; simp only [List.length_append, wordPow_singleton,
            List.length_replicate]; omega), hwa]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        wordPow_singleton, List.getElem?_replicate] at hg
      simp only [show m (Fin.last (k + 1)) - 1 < m (Fin.last (k + 1)) by omega, ↓reduceIte,
        Option.some.injEq] at hg
      exact hac hg
    · have hca_pref : pref.count a = k + 1 := by
        have haux : ∀ l : List (Fin (k + 1)),
            (l.flatMap fun i ↦ wordPow [c] (m i.castSucc) ++ [a]).count a = l.length := by
          intro l; induction l with
          | nil => simp
          | cons y ys ih =>
            rw [List.flatMap_cons, List.count_append, ih, List.count_append]
            simp [wordPow_singleton, List.count_replicate, hac.symm]; omega
        rw [haux, List.length_finRange]
      have hpref_split := finRange_split (k + 1) (fun i ↦ wordPow [c] (m i.castSucc) ++ [a]) r hr
      let Lpart := (List.finRange (k + 1 - r)).flatMap fun i ↦
        wordPow [c] (m (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]
      let Rpart := ((List.finRange r).flatMap fun i ↦
        wordPow [c] (m (⟨k + 1 - r + i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) ++
        wordPow [c] (m (Fin.last (k + 1)))
      have hfull : pref ++ wordPow [c] (m (Fin.last (k + 1))) = Lpart ++ Rpart := by
        simp only [pref, Lpart, Rpart]; rw [hpref_split, List.append_assoc]
      have hca_L : Lpart.count a = k + 1 - r := by
        have haux : ∀ l : List (Fin (k + 1 - r)),
            (l.flatMap fun i ↦
              wordPow [c] (m (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]).count a =
            l.length := by
          intro l; induction l with
          | nil => simp
          | cons y ys ih =>
            rw [List.flatMap_cons, List.count_append, ih, List.count_append]
            simp [wordPow_singleton, List.count_replicate, hac.symm]; omega
        rw [haux, List.length_finRange]
      have hca_x1 : x1.count a = k + 1 - r := by
        have h1 := congrArg (List.count a) hpref_eq
        simp only [List.count_append, hca_pref, wordPow_singleton, List.count_replicate,
          beq_self_eq_true, beq_iff_eq, hac.symm, ↓reduceIte] at h1
        omega
      let slot0 := wordPow [c] (m (⟨k + 1 - r, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]
      let restR := ((List.finRange (r - 1)).flatMap fun i ↦
        wordPow [c] (m (⟨k + 1 - r + 1 + i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) ++
        wordPow [c] (m (Fin.last (k + 1)))
      have hR_split : Rpart = slot0 ++ restR := by
        have hr1 : 1 ≤ r := by omega
        have hfin : List.finRange r = ⟨0, hr1⟩ :: (List.finRange (r - 1)).map
            (fun i : Fin (r - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin r)) := by
          apply List.ext_getElem
          · simp only [List.length_finRange, List.length_cons, List.length_map]; omega
          · intro i _ _
            cases i with
            | zero => simp
            | succ _ => simp
        simp only [Rpart, slot0, restR]
        rw [hfin, List.flatMap_cons, List.flatMap_map, List.append_assoc]
        have hslot : wordPow [c] (m (⟨k + 1 - r + 0, by omega⟩ : Fin (k + 1)).castSucc) ++ [a] =
            wordPow [c] (m (⟨k + 1 - r, by omega⟩ : Fin (k + 1)).castSucc) ++ [a] := by
          congr 3
        have hrest : ((List.finRange (r - 1)).flatMap fun x ↦
            wordPow [c] (m (⟨k + 1 - r + (x.1 + 1), by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) =
            ((List.finRange (r - 1)).flatMap fun x ↦
              wordPow [c] (m (⟨k + 1 - r + 1 + x.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) := by
          apply List.flatMap_congr; intro x _
          congr 3; exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
        rw [hslot, hrest]
      have hposA_ge : x1.length ≤ (Lpart ++ slot0).length := by
        by_contra hlt
        have htake_ge : (Lpart ++ slot0).length ≤ x1.length := by omega
        have h1 := congrArg (List.take (Lpart ++ slot0).length) (hpref_eq.trans hfull)
        rw [List.take_append_of_le_length htake_ge, hR_split, ← List.append_assoc Lpart slot0,
          List.take_append_of_le_length (le_refl _), List.take_length] at h1
        have hca1 : (x1.take (Lpart ++ slot0).length).count a ≤ x1.count a := by
          have := congrArg (List.count a) (List.take_append_drop (Lpart ++ slot0).length x1)
          rw [List.count_append] at this; omega
        rw [h1, List.count_append, hca_L] at hca1
        have hca_s0 : slot0.count a = 1 := by
          simp [slot0, wordPow_singleton, List.count_replicate, hac.symm]
        omega
      have hc_not_restR : c ∉ restR := by
        intro hcR
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hcR
        have hfull2 : pref ++ wordPow [c] (m (Fin.last (k + 1))) = (Lpart ++ slot0) ++ restR := by
          rw [hfull, hR_split, ← List.append_assoc]
        have hidx : (Lpart ++ slot0).length + ic <
            (pref ++ wordPow [c] (m (Fin.last (k + 1)))).length := by
          rw [hfull2]; simp only [List.length_append]; omega
        have hlt_r : (Lpart ++ slot0).length + ic - x1.length < r := by
          have hlen := congrArg List.length (hpref_eq.trans hfull2)
          simp only [List.length_append, wordPow_singleton,
            List.length_replicate] at hlen hposA_ge ⊢
          omega
        have hwa := hlast_a ((Lpart ++ slot0).length + ic - x1.length) hlt_r
        have hwc : (pref ++ wordPow [c] (m (Fin.last (k + 1))))[(Lpart ++ slot0).length + ic]'hidx =
            c := by
          have hg := congrArg (fun l ↦ l[(Lpart ++ slot0).length + ic]?) hfull2
          rw [List.getElem?_eq_getElem hidx, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hic, Option.some.injEq] at hg
          exact hg.trans hicEq
        have hsub : x1.length + ((Lpart ++ slot0).length + ic - x1.length) =
            (Lpart ++ slot0).length + ic := by omega
        exact hac (by rw [← hwa]; convert hwc using 2)
      have hc_in_restR : c ∈ restR := by
        apply List.mem_append_left
        rw [List.mem_flatMap]
        refine ⟨⟨t.1 - (k + 1 - r + 1), by omega⟩, List.mem_finRange _, ?_⟩
        apply List.mem_append_left
        have htEq : (⟨k + 1 - r + 1 + (t.1 - (k + 1 - r + 1)), by omega⟩ : Fin (k + 1)).castSucc =
            t := by ext; simp; omega
        rw [htEq, wordPow_singleton]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      exact hc_not_restR hc_in_restR
  refine ⟨m', ?_⟩
  have hsum_m' : ∑ i : Fin (k + 2), m' i = (∑ i : Fin (k + 2), m i) + 1 := by
    simp only [m']
    rw [Finset.sum_update_of_mem (Finset.mem_univ idx), Finset.sdiff_singleton_eq_erase]
    rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ idx)]
    omega
  have hm'_tail : ∀ t : Fin (k + 2), k + 1 - r < t.1 → m' t = 0 := by
    intro t ht
    have hne : t ≠ idx := fun h ↦ by subst h; simp [idx] at ht
    simp only [m', Function.update_of_ne hne]
    exact htail_zero t ht
  have hL_same : ((List.finRange (k + 1 - r)).flatMap fun i ↦
      wordPow [c] (m' (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) =
      ((List.finRange (k + 1 - r)).flatMap fun i ↦
      wordPow [c] (m (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) := by
    apply List.flatMap_congr; intro i _
    have hne : (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc ≠ idx := fun h ↦ by
      have := congrArg Fin.val h; simp [idx] at this; omega
    congr 2
    exact Function.update_of_ne hne (m idx + 1) m
  have hm_eq := flatMap_tail_zero (a := a) (c := c) hr m htail_zero
  have hm'_eq := flatMap_tail_zero (a := a) (c := c) hr m' hm'_tail
  rw [hL_same, show m' ⟨k + 1 - r, by omega⟩ = m idx + 1 by simp [m', idx]] at hm'_eq
  have hx1_eq : x1 = ((List.finRange (k + 1 - r)).flatMap fun i ↦
      wordPow [c] (m (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) ++ wordPow [c] (m idx) := by
    have h1 : x1 ++ wordPow [a] r =
        ((List.finRange (k + 1 - r)).flatMap fun i ↦
          wordPow [c] (m (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) ++
          wordPow [c] (m idx) ++ wordPow [a] r := hpref_eq.trans hm_eq
    exact List.append_cancel_right h1
  rw [hsum_m', hm'_eq, hx1_eq, hx3_eq, wordPow_succ_right [c], wordPow_succ [d]]
  simp [List.append_assoc]

/-- Exact equality `langICKk a b c d k = intLanguage (grammarKk a b c d k)`
(`main.tex:1058-1060`). -/
theorem langICKk_eq_intLanguage {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {k : ℕ} (hk : 1 ≤ k) :
    langICKk a b c d k = intLanguage (grammarKk a b c d k) := by
  let := Classical.decEq α
  let G := grammarKk a b c d k
  let p : SelectionPair α := ⟨selSufKk a b k, [([c], [d])]⟩
  have hPrime_in_G : ∀ (L R : List α), L ++ (wordPow [a] (k + 1) ++ [b]) ++ R ∈ intLanguage G →
      ∀ u ∈ langICKkPrime a b c d k, L ++ u ++ R ∈ intLanguage G := by
    intro L R hbase u hu
    rcases hu with ⟨m, rfl⟩
    suffices ∀ S : ℕ, ∀ f : Fin (k + 2) → ℕ, (∑ i : Fin (k + 2), f i) = S →
        L ++ (((List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (f i.castSucc) ++ [a]) ++
          wordPow [c] (f (Fin.last (k + 1))) ++ [b] ++ wordPow [d] (∑ i : Fin (k + 2), f i)) ++
          R ∈ intLanguage G from
      this (∑ i : Fin (k + 2), m i) m rfl
    intro S
    induction S with
    | zero =>
      intro f hf0
      have hf_all : ∀ i : Fin (k + 2), f i = 0 := fun i ↦ by
        have hle : f i ≤ ∑ j : Fin (k + 2), f j :=
          Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hflat : ((List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (f i.castSucc) ++ [a]) =
          wordPow [a] (k + 1) := by
        have hcongr : ((List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (f i.castSucc) ++ [a]) =
            ((List.finRange (k + 1)).flatMap fun _ ↦ wordPow [c] 0 ++ [a]) := by
          apply List.flatMap_congr; intro i _; rw [hf_all]
        rw [hcongr, finRange_zero_eq]
      rw [hflat, hf_all (Fin.last (k + 1)), hf0, wordPow_zero, List.append_nil, wordPow_zero,
        List.append_nil]
      exact hbase
    | succ S ih =>
      intro f hfS
      have hex : ∃ i : Fin (k + 2), 0 < f i := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin (k + 2), f i = 0 :=
          Finset.sum_eq_zero (fun i _ ↦ Nat.eq_zero_of_le_zero (hall i))
        omega
      let Spos : Finset (Fin (k + 2)) := Finset.univ.filter (fun i ↦ 0 < f i)
      have hne : Spos.Nonempty := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let j := Spos.max' hne
      have hj_pos : 0 < f j := (Finset.mem_filter.mp (Finset.max'_mem Spos hne)).2
      have hj_max : ∀ t : Fin (k + 2), j.1 < t.1 → f t = 0 := by
        intro t ht
        by_contra hne0
        have hmem : t ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ t, Nat.pos_of_ne_zero hne0⟩
        exact Nat.not_lt_of_ge (Finset.le_max' Spos t hmem) ht
      let f' : Fin (k + 2) → ℕ := Function.update f j (f j - 1)
      have hsum_f' : ∑ i : Fin (k + 2), f' i = S := by
        simp only [f']
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)] at hfS
        omega
      have hprev := ih f' hsum_f'
      let r := k + 1 - j.1
      have hr_le : r ≤ k + 1 := Nat.sub_le _ _
      have hj_eq : k + 1 - r = j.1 := by simp only [r]; omega
      have h1 := flatMap_tail_zero (a := a) (c := c) hr_le f (fun t ht ↦ hj_max t (by omega))
      have h2 := flatMap_tail_zero (a := a) (c := c) hr_le f' (fun t ht ↦ by
        have hne : t ≠ j := fun h ↦ by subst h; omega
        simp [f', Function.update_of_ne hne, hj_max t (by omega)])
      have hidx_j : (⟨k + 1 - r, by omega⟩ : Fin (k + 2)) = j := Fin.ext hj_eq
      rw [hidx_j] at h1 h2
      have hL_same : ((List.finRange (k + 1 - r)).flatMap fun i ↦
          wordPow [c] (f' (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) =
          ((List.finRange (k + 1 - r)).flatMap fun i ↦
          wordPow [c] (f (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) := by
        apply List.flatMap_congr; intro i _
        have hne : (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc ≠ j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        congr 2
        exact Function.update_of_ne hne (f j - 1) f
      rw [hL_same, show f' j = f j - 1 by simp [f']] at h2
      rw [h2, hsum_f'] at hprev
      rw [h1, hfS]
      have hc_step : wordPow [c] (f j) = wordPow [c] (f j - 1) ++ [c] := by
        conv_lhs => rw [show f j = (f j - 1) + 1 by omega, wordPow_succ_right]
      have hd_step : wordPow [d] (S + 1) = [d] ++ wordPow [d] S := by rw [wordPow_succ]
      rw [hc_step, hd_step]
      exact intStep_mem_intLanguage hprev (intStep_iff.mpr ⟨
        L ++ ((List.finRange (k + 1 - r)).flatMap fun i ↦
          wordPow [c] (f (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc) ++ [a]) ++
          wordPow [c] (f j - 1),
        wordPow [a] r ++ [b],
        wordPow [d] S ++ R,
        by simp [List.append_assoc],
        p, by simp [G, grammarKk, p], Or.inr ⟨r, hr_le, rfl⟩,
        ([c], [d]), by simp [p], by simp [List.append_assoc]⟩)
  ext w
  constructor
  · intro hw
    induction hw with
    | base hbase =>
      rcases hbase with hu | ⟨u, hu, rfl⟩
      · simpa using hPrime_in_G [] []
          (by simpa using axiom_mem_intLanguage (G := G) (by simp [G, grammarKk])) _ hu
      · have hax2 : (wordPow [c] k ++ wordPow [a] (2 * k - 1)) ++
            (wordPow [a] (k + 1) ++ [b]) ++ wordPow [d] k ∈ intLanguage G := by
          have hpow : wordPow [a] (2 * k - 1) ++ wordPow [a] (k + 1) = wordPow [a] (3 * k) := by
            rw [← wordPow_add]; congr 1; omega
          have hEq : (wordPow [c] k ++ wordPow [a] (2 * k - 1)) ++
              (wordPow [a] (k + 1) ++ [b]) ++ wordPow [d] k =
              wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k := by
            calc _ = wordPow [c] k ++ (wordPow [a] (2 * k - 1) ++ wordPow [a] (k + 1)) ++ [b] ++
                  wordPow [d] k := by simp [List.append_assoc]
              _ = _ := by rw [hpow]
          rw [hEq]
          exact axiom_mem_intLanguage (by simp [G, grammarKk])
        simpa [List.append_assoc] using
          hPrime_in_G (wordPow [c] k ++ wordPow [a] (2 * k - 1)) (wordPow [d] k) hax2 u hu
    | insert _ hz ih =>
      exact dyck_insert_closed hcd (P := fun z ↦ z ∈ intLanguage G)
        (fun u v huv ↦ intStep_mem_intLanguage huv (intStep_iff.mpr ⟨u, [], v, by simp,
          p, by simp [G, grammarKk, p], Or.inl rfl, ([c], [d]), by simp [p],
          by simp [List.append_assoc]⟩))
        ih ((mem_dyckLang_iff hcd).mp hz)
  · apply intLanguage_induction
    · intro x hx
      dsimp only [G, grammarKk] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact InsertDyck.base (Or.inl ⟨fun _ ↦ 0, by
          rw [finRange_zero_eq]; simp [wordPow_zero]⟩)
      · refine InsertDyck.base (Or.inr ⟨wordPow [a] (k + 1) ++ [b],
          ⟨fun _ ↦ 0, by rw [finRange_zero_eq]; simp [wordPow_zero]⟩, ?_⟩)
        have hpow : wordPow [a] (2 * k - 1) ++ wordPow [a] (k + 1) = wordPow [a] (3 * k) := by
          rw [← wordPow_add]; congr 1; omega
        calc wordPow [c] k ++ wordPow [a] (3 * k) ++ [b] ++ wordPow [d] k
            = wordPow [c] k ++ (wordPow [a] (2 * k - 1) ++ wordPow [a] (k + 1)) ++ [b] ++
                wordPow [d] k := by rw [hpow]
          _ = wordPow [c] k ++ wordPow [a] (2 * k - 1) ++ (wordPow [a] (k + 1) ++ [b]) ++
                wordPow [d] k := by simp [List.append_assoc]
    · intro x y _ hxL hstep
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      dsimp only [G, grammarKk] at hq
      simp only [List.mem_singleton] at hq; subst hq
      simp only [List.mem_singleton] at hctx; subst hctx
      rcases hx2S with rfl | ⟨r, hr, rfl⟩
      · have hcdD : [c, d] ∈ dyckLang c d := (mem_dyckLang_iff hcd).mpr
          ⟨mem_alphabetStar.mpr (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; simp [hz]),
            by simp [hcd, hcd.symm],
            fun i _ ↦ by cases i with | zero => simp | succ i' => cases i' <;> simp [hcd, hcd.symm]⟩
        change InsertDyck c d (langICKkDoublePrime a b c d k) x at hxL
        have hbase : InsertDyck c d (langICKkDoublePrime a b c d k) (x1 ++ x3) := by
          simpa [hxEq] using hxL
        change InsertDyck c d (langICKkDoublePrime a b c d k) (x1 ++ [c] ++ [] ++ [d] ++ x3)
        simpa [List.append_assoc] using InsertDyck.insert hbase hcdD
      · suffices ∀ w : List α, InsertDyck c d (langICKkDoublePrime a b c d k) w →
            ∀ x1 x3 : List α, w = x1 ++ (wordPow [a] r ++ [b]) ++ x3 →
            InsertDyck c d (langICKkDoublePrime a b c d k)
              (x1 ++ [c] ++ (wordPow [a] r ++ [b]) ++ [d] ++ x3) from
          this x hxL x1 x3 hxEq
        intro w0 hw0
        induction hw0 with
        | base hbase =>
          intro x1 x3 hEq
          rcases hbase with hu | ⟨u, hu, rfl⟩
          · exact InsertDyck.base (Or.inl (step_arb_langICKkPrime hab hac hbc hbd hr (hEq ▸ hu)))
          · have hprefix_le : (wordPow [c] k ++ wordPow [a] (2 * k - 1)).length ≤ x1.length := by
              rcases hu with ⟨m, rfl⟩
              let pref := (List.finRange (k + 1)).flatMap fun i ↦ wordPow [c] (m i.castSucc) ++ [a]
              have hca_pref : pref.count a = k + 1 := by
                have haux : ∀ l : List (Fin (k + 1)),
                    (l.flatMap fun i ↦ wordPow [c] (m i.castSucc) ++ [a]).count a = l.length := by
                  intro l; induction l with
                  | nil => simp
                  | cons y ys ih =>
                    rw [List.flatMap_cons, List.count_append, ih, List.count_append]
                    simp [wordPow_singleton, List.count_replicate, hac.symm]; omega
                rw [haux, List.length_finRange]
              have hlen_pref : k + 1 ≤ pref.length := by
                have := List.count_le_length (a := a) (l := pref); omega
              have hcb_pref : pref.count b = 0 := by
                apply List.count_eq_zero.mpr; intro hb
                simp only [pref, List.mem_flatMap, List.mem_append, wordPow_singleton,
                  List.mem_replicate, List.mem_singleton] at hb
                rcases hb with ⟨_, _, ⟨_, h⟩ | h⟩
                · exact hbc h
                · exact hab h.symm
              let posL := (wordPow [c] k ++ wordPow [a] (2 * k - 1) ++ pref ++
                wordPow [c] (m (Fin.last (k + 1)))).length
              have hpos_eq : (x1 ++ wordPow [a] r).length = posL := by
                have hg := congrArg (fun l ↦ l[(x1 ++ wordPow [a] r).length]?) hEq
                have hR : (x1 ++ (wordPow [a] r ++ [b]) ++ x3)[(x1 ++ wordPow [a] r).length]? =
                    some b := by
                  have hrew : x1 ++ (wordPow [a] r ++ [b]) ++ x3 =
                      (x1 ++ wordPow [a] r) ++ ([b] ++ x3) := by simp [List.append_assoc]
                  rw [hrew, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                rw [hR] at hg
                have hrewL : wordPow [c] k ++ wordPow [a] (2 * k - 1) ++
                    (pref ++ wordPow [c] (m (Fin.last (k + 1))) ++ [b] ++
                      wordPow [d] (∑ i : Fin (k + 2), m i)) ++ wordPow [d] k =
                    (wordPow [c] k ++ wordPow [a] (2 * k - 1) ++ pref ++
                      wordPow [c] (m (Fin.last (k + 1)))) ++
                      ([b] ++ (wordPow [d] (∑ i : Fin (k + 2), m i) ++ wordPow [d] k)) := by
                  simp [List.append_assoc]
                rw [hrewL] at hg
                by_contra hne
                rcases Nat.lt_or_gt.mp hne with hlt | hgt
                · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
                    Option.some.injEq] at hg
                  have hmem := hg ▸ List.getElem_mem hlt
                  simp only [List.mem_append, wordPow_singleton, List.mem_replicate] at hmem
                  rcases hmem with (((⟨_, h⟩ | ⟨_, h⟩) | h) | ⟨_, h⟩)
                  · exact hbc h
                  · exact hab h.symm
                  · exact (List.count_eq_zero.mp hcb_pref) h
                  · exact hbc h
                · rw [List.getElem?_append_right (by omega : posL ≤ (x1 ++ wordPow [a] r).length)]
                    at hg
                  rw [show (x1 ++ wordPow [a] r).length - posL =
                      ((x1 ++ wordPow [a] r).length - posL - 1) + 1 by omega,
                    List.singleton_append, List.getElem?_cons_succ, ← wordPow_add,
                    wordPow_singleton, List.getElem?_replicate] at hg
                  split_ifs at hg
                  exact hbd (Option.some.inj hg).symm
              simp only [posL, List.length_append, wordPow_singleton,
                List.length_replicate] at hpos_eq ⊢
              omega
            have hsuffix_le : (wordPow [d] k).length ≤ x3.length := by
              have hlen_le : (x1 ++ (wordPow [a] r ++ [b])).length ≤
                  (wordPow [c] k ++ wordPow [a] (2 * k - 1) ++ u).length := by
                by_contra hgt
                have hidx : (wordPow [c] k ++ wordPow [a] (2 * k - 1) ++ u).length ≤
                    (x1 ++ wordPow [a] r).length := by
                  simp only [List.length_append, List.length_singleton] at hgt ⊢; omega
                have hg := congrArg (fun l ↦ l[(x1 ++ wordPow [a] r).length]?) hEq
                have hR : (x1 ++ (wordPow [a] r ++ [b]) ++ x3)[(x1 ++ wordPow [a] r).length]? =
                    some b := by
                  have hrew : x1 ++ (wordPow [a] r ++ [b]) ++ x3 =
                      (x1 ++ wordPow [a] r) ++ ([b] ++ x3) := by simp [List.append_assoc]
                  rw [hrew, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                rw [hR, List.getElem?_append_right hidx, wordPow_singleton,
                  List.getElem?_replicate] at hg
                split_ifs at hg
                exact hbd (Option.some.inj hg).symm
              have hlenAll := congrArg List.length hEq
              simp only [List.length_append] at hlenAll hlen_le ⊢; omega
            let P := wordPow [c] k ++ wordPow [a] (2 * k - 1)
            let Q := wordPow [d] k
            have hx1_split : x1 = P ++ x1.drop P.length := by
              have h1 := congrArg (List.take P.length) hEq
              rw [List.append_assoc P, List.take_append_of_le_length (le_refl _), List.take_length,
                List.append_assoc x1, List.take_append_of_le_length hprefix_le] at h1
              conv_lhs => rw [← List.take_append_drop P.length x1, ← h1]
            have hx3_split : x3 = x3.take (x3.length - Q.length) ++ Q := by
              have hlenAll : P.length + u.length + Q.length =
                  x1.length + (wordPow [a] r ++ [b]).length + x3.length := by
                have h := congrArg List.length hEq
                simp only [P, Q, List.length_append] at h ⊢; omega
              have hQle : Q.length ≤ x3.length := hsuffix_le
              have h1 := congrArg (List.drop ((P ++ u).length)) hEq
              rw [List.drop_left] at h1
              have h2 : (x1 ++ (wordPow [a] r ++ [b]) ++ x3).drop (P ++ u).length =
                  x3.drop (x3.length - Q.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by
                    simp only [List.length_append] at hlenAll ⊢; omega),
                  List.nil_append]
                congr 1; simp only [List.length_append] at hlenAll ⊢; omega
              rw [h2] at h1
              conv_lhs => rw [← List.take_append_drop (x3.length - Q.length) x3, ← h1]
            have hu_eq : u = x1.drop P.length ++ (wordPow [a] r ++ [b]) ++
                x3.take (x3.length - Q.length) := by
              have h1 : P ++ u ++ Q = P ++ (x1.drop P.length ++ (wordPow [a] r ++ [b]) ++
                  x3.take (x3.length - Q.length)) ++ Q := by
                conv_lhs => rw [hEq, hx1_split, hx3_split]
                simp [List.append_assoc]
              exact List.append_cancel_left (List.append_cancel_right h1)
            have hu' := step_arb_langICKkPrime hab hac hbc hbd hr (hu_eq ▸ hu)
            refine InsertDyck.base (Or.inr ⟨_, hu', ?_⟩)
            conv_lhs => rw [hx1_split, hx3_split]
            simp [P, Q, List.append_assoc]
        | insert hprev hz ih =>
          rename_i u v z
          intro x1 x3 hEq
          have hz_no_ab : ∀ e ∈ z, e ≠ a ∧ e ≠ b := by
            have hzU := ((mem_dyckLang_iff hcd).mp hz).1
            intro e he
            have hm := mem_alphabetStar.mp hzU e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact ⟨hac.symm, hbc.symm⟩
            · exact ⟨had.symm, hbd.symm⟩
          by_cases hz_nil : z = []
          · subst hz_nil
            simpa using ih x1 x3 (by simpa using hEq)
          have hz_pos : 1 ≤ z.length := List.length_pos_of_ne_nil hz_nil
          have hdisj : (u ++ z).length ≤ x1.length ∨
              (x1 ++ (wordPow [a] r ++ [b])).length ≤ u.length := by
            by_contra hneg
            push Not at hneg
            rcases hneg with ⟨h1, h2⟩
            let idx := max u.length x1.length
            have hidx_z : idx - u.length < z.length := by
              dsimp only [idx]
              simp only [List.length_append, Nat.max_def] at h1 h2 ⊢
              split_ifs <;> omega
            have hidx_m : idx - x1.length < (wordPow [a] r ++ [b]).length := by
              dsimp only [idx]
              simp only [List.length_append, List.length_singleton, Nat.max_def] at h1 h2 ⊢
              split_ifs <;> omega
            have hget := congrArg (fun l ↦ l[idx]?) hEq
            rw [List.append_assoc u z v, List.getElem?_append_right (by simp only [idx]; omega),
              List.getElem?_append_left hidx_z, List.getElem?_eq_getElem hidx_z,
              List.append_assoc x1, List.getElem?_append_right (by simp only [idx]; omega),
              List.getElem?_append_left hidx_m, List.getElem?_eq_getElem hidx_m,
              Option.some.injEq] at hget
            have hmemZ : z[idx - u.length]'hidx_z ∈ z := List.getElem_mem hidx_z
            have hmemM : (wordPow [a] r ++ [b])[idx - x1.length]'hidx_m ∈ wordPow [a] r ++ [b] :=
              List.getElem_mem hidx_m
            rw [← hget] at hmemM
            simp only [List.mem_append, wordPow_singleton, List.mem_replicate,
              List.mem_singleton] at hmemM
            rcases hmemM with ⟨_, h⟩ | h
            · exact (hz_no_ab _ hmemZ).1 h
            · exact (hz_no_ab _ hmemZ).2 h
          rcases hdisj with hL | hR
          · let x1' := x1.drop (u ++ z).length
            have hx1_eq : x1 = u ++ z ++ x1' := by
              have h1 := congrArg (List.take (u ++ z).length) hEq
              rw [List.take_append_of_le_length (le_refl _), List.take_length,
                List.append_assoc x1, List.take_append_of_le_length hL] at h1
              conv_lhs => rw [← List.take_append_drop (u ++ z).length x1, ← h1]
            have hv_eq : v = x1' ++ (wordPow [a] r ++ [b]) ++ x3 := by
              have h1 : (u ++ z) ++ v = (u ++ z) ++ (x1' ++ (wordPow [a] r ++ [b]) ++ x3) := by
                conv_lhs => rw [hEq, hx1_eq]
                simp [List.append_assoc]
              exact List.append_cancel_left h1
            have hstep_prev := ih (u ++ x1') x3 (by rw [hv_eq]; simp [List.append_assoc])
            have hins := InsertDyck.insert
              (u := u) (v := x1' ++ [c] ++ (wordPow [a] r ++ [b]) ++ [d] ++ x3)
              (by simpa [List.append_assoc] using hstep_prev) hz
            simpa [hx1_eq, List.append_assoc] using hins
          · let u' := u.drop (x1 ++ (wordPow [a] r ++ [b])).length
            have hu_eq : u = x1 ++ (wordPow [a] r ++ [b]) ++ u' := by
              have h1 := congrArg (List.take (x1 ++ (wordPow [a] r ++ [b])).length) hEq
              rw [List.append_assoc u z v, List.take_append_of_le_length hR,
                List.take_append_of_le_length (le_refl _), List.take_length] at h1
              conv_lhs => rw [← List.take_append_drop (x1 ++ (wordPow [a] r ++ [b])).length u, h1]
            have hx3_eq : x3 = u' ++ z ++ v := by
              have h1 : (x1 ++ (wordPow [a] r ++ [b])) ++ (u' ++ z ++ v) =
                  (x1 ++ (wordPow [a] r ++ [b])) ++ x3 := by
                conv_rhs => rw [← hEq, hu_eq]
                simp [List.append_assoc]
              exact (List.append_cancel_left h1).symm
            have hstep_prev := ih x1 (u' ++ v) (by rw [hu_eq]; simp [List.append_assoc])
            have hins := InsertDyck.insert
              (u := x1 ++ [c] ++ (wordPow [a] r ++ [b]) ++ [d] ++ u') (v := v)
              (by simpa [List.append_assoc] using hstep_prev) hz
            simpa [hx3_eq, List.append_assoc] using hins

end Papers.arxiv_2208_14725
