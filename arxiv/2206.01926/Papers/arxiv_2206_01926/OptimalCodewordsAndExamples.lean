module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Chattopadhyay, Arnab Chakrabarti,
   "Optimal Codeword Construction for DNA-based Finite Automata", arXiv:2206.01926,
   https://arxiv.org/abs/2206.01926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01926.GraphsAndAlgorithms

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Optimal `(6, 4)` Codeword Set, Exact Optimality, and Concrete FSM Case Studies

This module formalizes the Appendix optimal 40-word `(6, 4)`-distinguished language and the
concrete finite automaton case studies of Anupam Chattopadhyay and Arnab Chakrabarti,
*"Optimal Codeword Construction for DNA-based Finite Automata"* (`arXiv:2206.01926`,
`main.tex`):

- The exact 40 six-letter DNA codewords `sym40Vec` / `sym40` from Appendix Table `table:sym40`
  (`main.tex:692-712`), kernel-verified to be a `(6, 4)`-distinguished language of cardinality
  `40` matching `sharpUpperBound 4 6 4 = 40`, proving
  `(conflictGraph dnaPairedAlphabet (by omega : 4 ≤ 6)).indepNum = 40` (`main.tex:598, 661`).
- Corollary (`main.tex:397, 638`): any 3-state, 39-symbol deterministic FSM admits a valid
  `(6, 4)` DNA encoding using `sym40` (reserving one codeword as the terminal symbol),
  improving Soreni et al.'s 37-symbol bound.
- Section 3 example FSM (`main.tex:463-469`): `endsWithZeroFSM` accepting binary strings
  ending with `0`, encoded via `{ATTGC, AGTCA, TCGTG}` for `(p, l) = (5, 4)` and simulated on
  input `110` to reach the accepting state `S₁`.
- Section 5.1 divisibility-by-5 FSM (`main.tex:637-649, 717-723`): `divBy5FSM` accepting
  binary strings whose numeric value is divisible by `5`, encoded at `(p, l) = (8, 4)`
  (5 states, 2 symbols) and verified on `1110` (`14`, rejected) and `1111` (`15`, accepted).
- Tightness witnesses at `(2, 2)` (`indepNum = 6`) and `(3, 2)` (`indepNum = 3`) and
  unconditional joint-hypothesis non-vacuity witnesses for the main structures and theorems.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_01926

/-! ## General Left-Inverse Verification Lemma -/

section LeftInverseCert

variable {α : Type*}

/-- Verification principle for concrete `(p, l)`-distinguished languages: if a map
`inv : (Fin l → α) → ℕ` separates all `m * (p - l + 1)` subwords (mapped to even indices
`i * (2 * (p - l + 1)) + 2 * k`) and their `m * (p - l + 1)` complements (mapped to odd
indices `i * (2 * (p - l + 1)) + 2 * k + 1`), and no subword is a palindrome, then
`v : Fin m → (Fin p → α)` is injective and `Finset.univ.image v` is a `(p, l)`-distinguished
language of cardinality `m`. -/
theorem isDistinguished_of_left_inverse [DecidableEq α] (P : PairedAlphabet α)
    {m p l : ℕ} (hlp : l ≤ p) (v : Fin m → (Fin p → α)) (inv : (Fin l → α) → ℕ)
    (hnp : ∀ i : Fin m, ∀ k : Fin (p - l + 1), ¬ IsPalindrome P (subwordAt hlp (v i) k))
    (hsub : ∀ i : Fin m, ∀ k : Fin (p - l + 1),
      inv (subwordAt hlp (v i) k) = i.1 * (2 * (p - l + 1)) + k.1 * 2)
    (hcomp : ∀ i : Fin m, ∀ k : Fin (p - l + 1),
      inv (wordComp P (subwordAt hlp (v i) k)) = i.1 * (2 * (p - l + 1)) + k.1 * 2 + 1) :
    IsDistinguished P hlp (Finset.univ.image v) ∧ (Finset.univ.image v).card = m := by
  have hinj : Function.Injective v := by
    intro i j hij
    have h0 := congrArg (fun w ↦ inv (subwordAt hlp w ⟨0, by omega⟩)) hij
    rw [hsub i ⟨0, by omega⟩, hsub j ⟨0, by omega⟩] at h0
    have hpos : 0 < 2 * (p - l + 1) := by omega
    have hmul : i.1 * (2 * (p - l + 1)) = j.1 * (2 * (p - l + 1)) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hmul)
  refine ⟨?_, ?_⟩
  · rw [isDistinguished_iff_rules]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw u hu
      rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
      rcases (mem_subwords_iff.mp hu) with ⟨k, rfl⟩
      exact hnp i k
    · intro w hw k₁ k₂ hk
      rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
      have hval := congrArg inv hk
      rw [hsub i k₁, hsub i k₂] at hval
      exact Fin.ext (by omega)
    · intro w hw w' hw' hne
      rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨j, -, rfl⟩
      rw [Finset.disjoint_left]
      intro u hu hu'
      rcases (mem_subwords_iff.mp hu) with ⟨k₁, rfl⟩
      rcases (mem_subwords_iff.mp hu') with ⟨k₂, hk₂⟩
      have hval := congrArg inv hk₂
      rw [hsub j k₂, hsub i k₁] at hval
      have hij : i.1 = j.1 := by
        have hlt1 : k₁.1 * 2 < 2 * (p - l + 1) := by omega
        have hlt2 : k₂.1 * 2 < 2 * (p - l + 1) := by omega
        have hval' : (2 * (p - l + 1)) * j.1 + k₂.1 * 2 =
            (2 * (p - l + 1)) * i.1 + k₁.1 * 2 := by
          simpa [Nat.mul_comm] using hval
        have hdiv := congrArg (· / (2 * (p - l + 1))) hval'
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hlt1] at hdiv
        omega
      exact hne (congrArg v (Fin.ext hij))
    · intro w hw w' hw'
      rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨j, -, rfl⟩
      rw [Finset.disjoint_left]
      intro u hu hu'
      rcases (mem_subwords_iff.mp hu) with ⟨k₁, rfl⟩
      rw [mem_compSubwords_iff] at hu'
      rcases (mem_subwords_iff.mp hu') with ⟨k₂, hk₂⟩
      have hrev : subwordAt hlp (v i) k₁ = wordComp P (subwordAt hlp (v j) k₂) := by
        rw [hk₂, wordComp_wordComp]
      have hval := congrArg inv hrev
      rw [hsub i k₁, hcomp j k₂] at hval
      have hmod := congrArg (· % 2) hval
      have hlhs : (i.1 * (2 * (p - l + 1)) + k₁.1 * 2) % 2 = 0 := by
        simp [Nat.add_mod, Nat.mul_mod]
      have hrhs : (j.1 * (2 * (p - l + 1)) + k₂.1 * 2 + 1) % 2 = 1 := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [hlhs, hrhs] at hmod
      omega
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end LeftInverseCert

/-! ## Appendix Optimal 40-Word `(6, 4)`-Distinguished Language (`main.tex:692-712`) -/

/-- The 40 six-letter DNA codewords reported in Appendix Table `table:sym40`
(`main.tex:700-707`) for enzyme `BbvI` (`p = 6, l = 4`). -/
@[expose]
def sym40Vec (i : Fin 40) : Fin 6 → DNABase :=
  match i.1 with
  | 0 => ![.C, .G, .A, .A, .A, .A]
  | 1 => ![.A, .T, .G, .G, .A, .A]
  | 2 => ![.C, .C, .T, .G, .A, .A]
  | 3 => ![.T, .G, .A, .C, .A, .A]
  | 4 => ![.T, .C, .G, .T, .A, .A]
  | 5 => ![.A, .C, .C, .A, .G, .A]
  | 6 => ![.C, .G, .A, .G, .G, .A]
  | 7 => ![.G, .A, .C, .G, .G, .A]
  | 8 => ![.G, .A, .A, .C, .G, .A]
  | 9 => ![.A, .T, .C, .C, .G, .A]
  | 10 => ![.C, .T, .A, .T, .G, .A]
  | 11 => ![.A, .T, .G, .T, .G, .A]
  | 12 => ![.T, .A, .A, .A, .C, .A]
  | 13 => ![.T, .A, .G, .C, .C, .A]
  | 14 => ![.C, .G, .C, .C, .C, .A]
  | 15 => ![.G, .A, .T, .T, .C, .A]
  | 16 => ![.C, .A, .G, .G, .T, .A]
  | 17 => ![.G, .G, .T, .G, .T, .A]
  | 18 => ![.T, .A, .A, .C, .T, .A]
  | 19 => ![.T, .C, .C, .C, .T, .A]
  | 20 => ![.C, .C, .T, .C, .T, .A]
  | 21 => ![.G, .T, .A, .T, .T, .A]
  | 22 => ![.T, .A, .G, .T, .T, .A]
  | 23 => ![.C, .G, .G, .C, .A, .G]
  | 24 => ![.A, .C, .T, .C, .A, .G]
  | 25 => ![.A, .A, .A, .T, .A, .G]
  | 26 => ![.C, .A, .G, .T, .A, .G]
  | 27 => ![.T, .C, .T, .T, .A, .G]
  | 28 => ![.G, .C, .A, .A, .G, .G]
  | 29 => ![.A, .G, .T, .G, .G, .G]
  | 30 => ![.G, .G, .T, .T, .G, .G]
  | 31 => ![.C, .G, .C, .A, .C, .G]
  | 32 => ![.A, .C, .A, .G, .C, .G]
  | 33 => ![.G, .G, .G, .G, .C, .G]
  | 34 => ![.A, .A, .T, .G, .C, .G]
  | 35 => ![.C, .G, .A, .C, .C, .G]
  | 36 => ![.A, .T, .C, .T, .C, .G]
  | 37 => ![.G, .T, .T, .T, .C, .G]
  | 38 => ![.G, .C, .G, .A, .T, .G]
  | _ => ![.C, .T, .T, .C, .T, .G]

/-- The 40-word optimal `(6, 4)`-distinguished DNA language (`main.tex:692-712`). -/
def sym40 : Finset (Fin 6 → DNABase) :=
  Finset.univ.image sym40Vec

private def pick4 (b : DNABase) (v0 v1 v2 v3 : ℕ) : ℕ :=
  match b with
  | .A => v0
  | .C => v1
  | .G => v2
  | .T => v3

/-- Constant-time 4-base dispatch table inverting the 240 subwords and complements of `sym40`. -/
private def sym40Inv (u : Fin 4 → DNABase) : ℕ :=
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  match a, b with
  | .A, .A => pick4 c
      (pick4 d 4 74 225 150) (pick4 d 76 185 50 110)
      (pick4 d 237 227 172 95) (pick4 d 152 167 204 0)
  | .A, .C => pick4 c
      (pick4 d 22 69 192 107) (pick4 d 30 179 214 9)
      (pick4 d 52 209 44 0) (pick4 d 112 144 19 17)
  | .A, .G => pick4 c
      (pick4 d 163 239 219 125) (pick4 d 25 80 196 0)
      (pick4 d 40 57 115 98) (pick4 d 158 149 174 134)
  | .A, .T => pick4 c
      (pick4 d 129 63 154 0) (pick4 d 133 54 79 216)
      (pick4 d 64 206 6 66) (pick4 d 130 92 109 73)
  | .C, .A => pick4 c
      (pick4 d 223 183 170 137) (pick4 d 105 177 190 71)
      (pick4 d 34 194 96 156) (pick4 d 127 161 0 29)
  | .C, .C => pick4 c
      (pick4 d 181 103 32 101) (pick4 d 88 199 201 116)
      (pick4 d 58 203 0 141) (pick4 d 118 120 12 11)
  | .C, .G => pick4 c
      (pick4 d 0 210 36 230) (pick4 d 186 84 0 229)
      (pick4 d 46 138 87 83) (pick4 d 26 143 189 169)
  | .C, .T => pick4 c
      (pick4 d 91 233 0 60) (pick4 d 146 39 220 122)
      (pick4 d 14 43 213 21) (pick4 d 164 234 49 3)
  | .G, .A => pick4 c
      (pick4 d 2 48 235 165) (pick4 d 20 212 42 15)
      (pick4 d 123 221 38 147) (pick4 d 61 0 232 90)
  | .G, .C => pick4 c
      (pick4 d 168 188 142 27) (pick4 d 82 86 139 47)
      (pick4 d 228 0 85 187) (pick4 d 231 37 211 1)
  | .G, .G => pick4 c
      (pick4 d 10 13 121 119) (pick4 d 140 0 202 59)
      (pick4 d 117 200 198 89) (pick4 d 100 33 102 180)
  | .G, .T => pick4 c
      (pick4 d 28 0 160 126) (pick4 d 157 97 195 35)
      (pick4 d 70 191 176 104) (pick4 d 136 171 182 222)
  | .T, .A => pick4 c
      (pick4 d 72 108 93 131) (pick4 d 67 7 207 65)
      (pick4 d 217 78 55 132) (pick4 d 0 155 62 128)
  | .T, .C => pick4 c
      (pick4 d 135 175 148 159) (pick4 d 99 114 56 41)
      (pick4 d 0 197 81 24) (pick4 d 124 218 238 162)
  | .T, .G => pick4 c
      (pick4 d 16 18 145 113) (pick4 d 0 45 208 53)
      (pick4 d 8 215 178 31) (pick4 d 106 193 68 23)
  | .T, .T => pick4 c
      (pick4 d 0 205 166 153) (pick4 d 94 173 226 236)
      (pick4 d 111 51 184 77) (pick4 d 151 224 75 5)

private theorem sym40_not_pal :
    ∀ i : Fin 40, ∀ k : Fin 3,
      ¬ IsPalindrome dnaPairedAlphabet (subwordAt (by decide : 4 ≤ 6) (sym40Vec i) k) := by
  decide

private theorem sym40_inv_sub :
    ∀ i : Fin 40, ∀ k : Fin 3,
      sym40Inv (subwordAt (by decide : 4 ≤ 6) (sym40Vec i) k) = i.1 * 6 + k.1 * 2 := by
  decide

private theorem sym40_inv_comp :
    ∀ i : Fin 40, ∀ k : Fin 3,
      sym40Inv (wordComp dnaPairedAlphabet (subwordAt (by decide : 4 ≤ 6) (sym40Vec i) k)) =
        i.1 * 6 + k.1 * 2 + 1 := by
  decide

/-- Appendix Table `table:sym40` (`main.tex:692-712`) is a valid `(6, 4)`-distinguished DNA
language of cardinality `40`. -/
theorem sym40_isDistinguished_and_card :
    IsDistinguished dnaPairedAlphabet (by decide : 4 ≤ 6) sym40 ∧ sym40.card = 40 :=
  isDistinguished_of_left_inverse dnaPairedAlphabet (by decide : 4 ≤ 6) sym40Vec sym40Inv
    sym40_not_pal sym40_inv_sub sym40_inv_comp

/-- Exact optimality theorem for `(p, l) = (6, 4)` (`main.tex:357, 598, 661, 692-712`):
the maximum cardinality of a `(6, 4)`-distinguished DNA language—equivalently, the
independence number of the conflict graph `G_{6,4}`—is exactly `40`. -/
theorem indepNum_conflictGraph_6_4 :
    (conflictGraph dnaPairedAlphabet (by decide : 4 ≤ 6)).indepNum = 40 := by
  have hle : (conflictGraph dnaPairedAlphabet (by decide : 4 ≤ 6)).indepNum ≤ 40 := by
    have h := indepNum_conflictGraph_le_sharp dnaPairedAlphabet (by decide : 4 ≤ 6)
    rwa [card_dnaBase, sharpUpperBound_dna_6_4] at h
  have hge : 40 ≤ (conflictGraph dnaPairedAlphabet (by decide : 4 ≤ 6)).indepNum := by
    have h := card_le_indepNum_conflictGraph dnaPairedAlphabet (by decide : 4 ≤ 6)
      sym40_isDistinguished_and_card.1
    simpa [sym40_isDistinguished_and_card.2] using h
  omega

/-- Every `(6, 4)`-distinguished DNA language has cardinality at most `40`, and `sym40`
attains equality (`main.tex:598, 661`). -/
theorem sym40_maximum_distinguished :
    ∀ L : Finset (Fin 6 → DNABase),
      IsDistinguished dnaPairedAlphabet (by decide : 4 ≤ 6) L → L.card ≤ 40 := by
  intro L hL
  have h := distinguished_card_le_sharp dnaPairedAlphabet (by decide : 4 ≤ 6) hL
  rwa [card_dnaBase, sharpUpperBound_dna_6_4] at h

/-- Corollary (`main.tex:397, 638`): using `sym40` (with one codeword reserved for termination),
any deterministic finite state machine with at most `3` states and at most `39` input symbols
admits a valid `(6, 4)` DNA encoding, improving Soreni et al.'s `37`-symbol bound. -/
theorem exists_dnaEncoding_3_state_39_symbol {S Γ : Type*} [Fintype S] [Fintype Γ]
    (M : Cslib.Automata.DA.FinAcc S Γ) (hS : Fintype.card S ≤ 3) (hΓ : Fintype.card Γ ≤ 39) :
    Nonempty (DNAFSMEncoding dnaPairedAlphabet (by decide : 4 ≤ 6) M) := by
  have hcard_sym40 : sym40.card = 40 := sym40_isDistinguished_and_card.2
  have hterm_mem : sym40Vec 0 ∈ sym40 := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have hcard_erase : (sym40.erase (sym40Vec 0)).card = 39 := by
    rw [Finset.card_erase_of_mem hterm_mem, hcard_sym40]
  have hΓ_le : Fintype.card Γ ≤ Fintype.card { w // w ∈ sym40.erase (sym40Vec 0) } := by
    rw [Fintype.card_coe, hcard_erase]
    exact hΓ
  have hS_le : Fintype.card S ≤ Fintype.card (Fin (6 - 4 + 1)) := by
    simpa using hS
  obtain ⟨eΓ⟩ := Function.Embedding.nonempty_of_card_le hΓ_le
  obtain ⟨eS⟩ := Function.Embedding.nonempty_of_card_le hS_le
  refine ⟨{
    codewords := sym40
    distinguished := sym40_isDistinguished_and_card.1
    terminal := sym40Vec 0
    terminal_mem := hterm_mem
    encodeSymbol := eΓ.trans ⟨Subtype.val, Subtype.val_injective⟩
    encodeSymbol_mem := fun a ↦ (Finset.mem_erase.mp (eΓ a).2).2
    encodeSymbol_ne_terminal := fun a ↦ (Finset.mem_erase.mp (eΓ a).2).1
    encodeState := eS
  }⟩

/-! ## Section 3 Example FSM: Binary Strings Ending with `0` (`main.tex:463-469`) -/

/-- The 2-state, 2-symbol FSM of Section 3 (`main.tex:464-468`), accepting binary strings
ending with `0` (`false` represents `0`, `true` represents `1`; state `0` is `S₀`, state `1`
is the accepting state `S₁`). -/
@[expose]
def endsWithZeroFSM : Cslib.Automata.DA.FinAcc (Fin 2) Bool where
  tr _ b := if b then 0 else 1
  start := 0
  accept := {1}

/-- Exact language characterization of `endsWithZeroFSM`: it accepts a binary word `xs` iff
`xs` is nonempty and ends with `0` (`false`). -/
theorem endsWithZeroFSM_accepts_iff (xs : List Bool) :
    Cslib.Automata.Acceptor.Accepts endsWithZeroFSM xs ↔ xs.getLast? = some false := by
  change endsWithZeroFSM.mtr 0 xs ∈ ({1} : Set (Fin 2)) ↔ xs.getLast? = some false
  cases xs using List.reverseRecOn with
  | nil =>
    simp [Cslib.FLTS.mtr_nil_eq]
  | append_singleton ys b =>
    rw [Cslib.FLTS.mtr_concat_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    cases b <;> simp [endsWithZeroFSM]

/-- The three `(5, 4)` DNA codewords from Section 3 (`main.tex:466`):
`w₀ = ATTGC`, `w₁ = AGTCA`, `t = TCGTG`. -/
@[expose]
def sec3CodewordVec : Fin 3 → Fin 5 → DNABase
  | 0 => ![.A, .T, .T, .G, .C]
  | 1 => ![.A, .G, .T, .C, .A]
  | 2 => ![.T, .C, .G, .T, .G]

/-- The `(5, 4)`-distinguished language `{ATTGC, AGTCA, TCGTG}` of Section 3 (`main.tex:466`). -/
def sec3Codewords : Finset (Fin 5 → DNABase) :=
  Finset.univ.image sec3CodewordVec

private def sec3Inv (u : Fin 4 → DNABase) : ℕ :=
  if u = ![.A, .T, .T, .G] then 0
  else if u = ![.T, .A, .A, .C] then 1
  else if u = ![.T, .T, .G, .C] then 2
  else if u = ![.A, .A, .C, .G] then 3
  else if u = ![.A, .G, .T, .C] then 4
  else if u = ![.T, .C, .A, .G] then 5
  else if u = ![.G, .T, .C, .A] then 6
  else if u = ![.C, .A, .G, .T] then 7
  else if u = ![.T, .C, .G, .T] then 8
  else if u = ![.A, .G, .C, .A] then 9
  else if u = ![.C, .G, .T, .G] then 10
  else if u = ![.G, .C, .A, .C] then 11
  else 0

/-- `{ATTGC, AGTCA, TCGTG}` is a `(5, 4)`-distinguished DNA language of cardinality `3`
(`main.tex:466`). -/
theorem sec3Codewords_isDistinguished_and_card :
    IsDistinguished dnaPairedAlphabet (by decide : 4 ≤ 5) sec3Codewords ∧
      sec3Codewords.card = 3 :=
  isDistinguished_of_left_inverse dnaPairedAlphabet (by decide : 4 ≤ 5) sec3CodewordVec sec3Inv
    (by decide) (by decide) (by decide)

/-- The concrete `(5, 4)` DNA encoding of `endsWithZeroFSM` from Section 3 (`main.tex:466`). -/
def sec3Encoding :
    DNAFSMEncoding dnaPairedAlphabet (by decide : 4 ≤ 5) endsWithZeroFSM where
  codewords := sec3Codewords
  distinguished := sec3Codewords_isDistinguished_and_card.1
  terminal := sec3CodewordVec 2
  terminal_mem := Finset.mem_image_of_mem _ (Finset.mem_univ 2)
  encodeSymbol :=
    ⟨fun b ↦ if b then sec3CodewordVec 1 else sec3CodewordVec 0, by
      intro a b hab
      cases a <;> cases b <;> first | rfl | (exfalso; revert hab; decide)⟩
  encodeSymbol_mem := fun b ↦ by
    cases b
    · exact Finset.mem_image_of_mem sec3CodewordVec (Finset.mem_univ (0 : Fin 3))
    · exact Finset.mem_image_of_mem sec3CodewordVec (Finset.mem_univ (1 : Fin 3))
  encodeSymbol_ne_terminal := fun b ↦ by
    cases b <;> decide
  encodeState := ⟨fun s ↦ s, fun _ _ h ↦ h⟩

/-- Simulation verification on input `110` (`[true, true, false]`, `main.tex:468`):
after 3 restriction-ligation steps, `sec3Encoding` terminates in accepting state `S₁` (`1`). -/
theorem sec3_simulate_110 :
    sec3Encoding.simulate 3
        (sec3Encoding.encodeState endsWithZeroFSM.start,
          sec3Encoding.encodeTape [true, true, false]) =
      (sec3Encoding.encodeState 1, [sec3Encoding.terminal]) ∧
    Cslib.Automata.Acceptor.Accepts endsWithZeroFSM [true, true, false] := by
  constructor
  · have h := sec3Encoding.simulate_encodeTape endsWithZeroFSM.start [true, true, false]
    have hm : endsWithZeroFSM.mtr endsWithZeroFSM.start [true, true, false] = 1 := by
      change endsWithZeroFSM.mtr 0 ([true, true] ++ [false]) = 1
      rw [Cslib.FLTS.mtr_concat_eq]
      rfl
    simpa [hm] using h
  · rw [endsWithZeroFSM_accepts_iff]
    rfl

/-! ## Section 5.1 Example FSM: Divisibility by 5 (`main.tex:637-649, 717-723`) -/

/-- Big-endian binary value of a bitstring (`false` = 0, `true` = 1). -/
@[expose]
def binVal (xs : List Bool) : ℕ :=
  xs.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

private theorem binVal_append_singleton (xs : List Bool) (b : Bool) :
    binVal (xs ++ [b]) = 2 * binVal xs + if b then 1 else 0 := by
  simp [binVal]

/-- The 5-state, 2-symbol FSM of Section 5.1 (`main.tex:637-649`), tracking the residue
modulo `5` of a binary string read most-significant bit first. -/
@[expose]
def divBy5FSM : Cslib.Automata.DA.FinAcc (Fin 5) Bool where
  tr s b := ⟨(2 * s.1 + if b then 1 else 0) % 5, by omega⟩
  start := 0
  accept := {0}

/-- Exact state invariant of `divBy5FSM`: after reading `xs` from state `0`, the automaton is
in state `binVal xs % 5`. -/
theorem divBy5FSM_mtr_val (xs : List Bool) :
    (divBy5FSM.mtr 0 xs).1 = binVal xs % 5 := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp [Cslib.FLTS.mtr_nil_eq, binVal]
  | append_singleton ys b ih =>
    rw [Cslib.FLTS.mtr_concat_eq, binVal_append_singleton]
    change (2 * (divBy5FSM.mtr 0 ys).1 + if b then 1 else 0) % 5 = _
    rw [ih, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- Exact language characterization of `divBy5FSM` (`main.tex:638`): it accepts a binary word
`xs` iff the natural number represented by `xs` is divisible by `5`. -/
theorem divBy5FSM_accepts_iff (xs : List Bool) :
    Cslib.Automata.Acceptor.Accepts divBy5FSM xs ↔ 5 ∣ binVal xs := by
  change divBy5FSM.mtr 0 xs ∈ ({0} : Set (Fin 5)) ↔ 5 ∣ binVal xs
  rw [Set.mem_singleton_iff, Fin.ext_iff, divBy5FSM_mtr_val, Nat.dvd_iff_mod_eq_zero]
  rfl

/-- Three explicit 8-letter DNA codewords (`AAAACAAA`, `AAAGAAAT`, `AACCAACG`) forming an
`(8, 4)`-distinguished language suitable for encoding the 5-state, 2-symbol divisibility-by-5
FSM (`main.tex:638`). -/
@[expose]
def divBy5CodewordVec : Fin 3 → Fin 8 → DNABase
  | 0 => ![.A, .A, .A, .A, .C, .A, .A, .A]
  | 1 => ![.A, .A, .A, .G, .A, .A, .A, .T]
  | 2 => ![.A, .A, .C, .C, .A, .A, .C, .G]

/-- The 3-word `(8, 4)`-distinguished language for `divBy5FSM`. -/
def divBy5Codewords : Finset (Fin 8 → DNABase) :=
  Finset.univ.image divBy5CodewordVec

private def divBy5Inv (u : Fin 4 → DNABase) : ℕ :=
  if u = ![.A, .A, .A, .A] then 0
  else if u = ![.T, .T, .T, .T] then 1
  else if u = ![.A, .A, .A, .C] then 2
  else if u = ![.T, .T, .T, .G] then 3
  else if u = ![.A, .A, .C, .A] then 4
  else if u = ![.T, .T, .G, .T] then 5
  else if u = ![.A, .C, .A, .A] then 6
  else if u = ![.T, .G, .T, .T] then 7
  else if u = ![.C, .A, .A, .A] then 8
  else if u = ![.G, .T, .T, .T] then 9
  else if u = ![.A, .A, .A, .G] then 10
  else if u = ![.T, .T, .T, .C] then 11
  else if u = ![.A, .A, .G, .A] then 12
  else if u = ![.T, .T, .C, .T] then 13
  else if u = ![.A, .G, .A, .A] then 14
  else if u = ![.T, .C, .T, .T] then 15
  else if u = ![.G, .A, .A, .A] then 16
  else if u = ![.C, .T, .T, .T] then 17
  else if u = ![.A, .A, .A, .T] then 18
  else if u = ![.T, .T, .T, .A] then 19
  else if u = ![.A, .A, .C, .C] then 20
  else if u = ![.T, .T, .G, .G] then 21
  else if u = ![.A, .C, .C, .A] then 22
  else if u = ![.T, .G, .G, .T] then 23
  else if u = ![.C, .C, .A, .A] then 24
  else if u = ![.G, .G, .T, .T] then 25
  else if u = ![.C, .A, .A, .C] then 26
  else if u = ![.G, .T, .T, .G] then 27
  else if u = ![.A, .A, .C, .G] then 28
  else if u = ![.T, .T, .G, .C] then 29
  else 0

theorem divBy5Codewords_isDistinguished_and_card :
    IsDistinguished dnaPairedAlphabet (by decide : 4 ≤ 8) divBy5Codewords ∧
      divBy5Codewords.card = 3 :=
  isDistinguished_of_left_inverse dnaPairedAlphabet (by decide : 4 ≤ 8) divBy5CodewordVec
    divBy5Inv (by decide) (by decide) (by decide)

/-- Explicit `(8, 4)` DNA encoding of the 5-state, 2-symbol divisibility-by-5 FSM
(`main.tex:638`). -/
def divBy5Encoding :
    DNAFSMEncoding dnaPairedAlphabet (by decide : 4 ≤ 8) divBy5FSM where
  codewords := divBy5Codewords
  distinguished := divBy5Codewords_isDistinguished_and_card.1
  terminal := divBy5CodewordVec 2
  terminal_mem := Finset.mem_image_of_mem _ (Finset.mem_univ 2)
  encodeSymbol :=
    ⟨fun b ↦ if b then divBy5CodewordVec 1 else divBy5CodewordVec 0, by
      intro a b hab
      cases a <;> cases b <;> first | rfl | (exfalso; revert hab; decide)⟩
  encodeSymbol_mem := fun b ↦ by
    cases b
    · exact Finset.mem_image_of_mem divBy5CodewordVec (Finset.mem_univ (0 : Fin 3))
    · exact Finset.mem_image_of_mem divBy5CodewordVec (Finset.mem_univ (1 : Fin 3))
  encodeSymbol_ne_terminal := fun b ↦ by
    cases b <;> decide
  encodeState := ⟨fun s ↦ s, fun _ _ h ↦ h⟩

/-- Verification of the divisibility-by-5 FSM on binary word `1110` (`14`, rejected,
Figure `fig:div5_noa`, `main.tex:720`) and `1111` (`15`, accepted). -/
theorem divBy5_examples :
    ¬ Cslib.Automata.Acceptor.Accepts divBy5FSM [true, true, true, false] ∧
      Cslib.Automata.Acceptor.Accepts divBy5FSM [true, true, true, true] := by
  rw [divBy5FSM_accepts_iff, divBy5FSM_accepts_iff]
  decide

/-! ## Small-Parameter Tightness and Non-Vacuity Witnesses -/

/-- Six `(2, 2)`-distinguished DNA codewords `{AA, AC, AG, CA, CC, CT}` attaining the sharp
upper bound `sharpUpperBound 4 2 2 = 6`. -/
@[expose]
def sym6Len2Vec : Fin 6 → Fin 2 → DNABase
  | 0 => ![.A, .A]
  | 1 => ![.A, .C]
  | 2 => ![.A, .G]
  | 3 => ![.C, .A]
  | 4 => ![.C, .C]
  | 5 => ![.C, .T]

private def sym6Len2Inv (u : Fin 2 → DNABase) : ℕ :=
  if u = ![.A, .A] then 0
  else if u = ![.T, .T] then 1
  else if u = ![.A, .C] then 2
  else if u = ![.T, .G] then 3
  else if u = ![.A, .G] then 4
  else if u = ![.T, .C] then 5
  else if u = ![.C, .A] then 6
  else if u = ![.G, .T] then 7
  else if u = ![.C, .C] then 8
  else if u = ![.G, .G] then 9
  else if u = ![.C, .T] then 10
  else if u = ![.G, .A] then 11
  else 0

/-- Exact optimality at `(p, l) = (2, 2)`: `(conflictGraph dnaPairedAlphabet _).indepNum = 6`,
attaining `sharpUpperBound 4 2 2 = 6`. -/
theorem indepNum_conflictGraph_2_2 :
    (conflictGraph dnaPairedAlphabet (by decide : 2 ≤ 2)).indepNum = 6 := by
  have hcert :=
    isDistinguished_of_left_inverse dnaPairedAlphabet (by decide : 2 ≤ 2) sym6Len2Vec
      sym6Len2Inv (by decide) (by decide) (by decide)
  have hle : (conflictGraph dnaPairedAlphabet (by decide : 2 ≤ 2)).indepNum ≤ 6 := by
    have h := indepNum_conflictGraph_le_sharp dnaPairedAlphabet (by decide : 2 ≤ 2)
    rwa [card_dnaBase, sharpUpperBound_dna_2_2] at h
  have hge : 6 ≤ (conflictGraph dnaPairedAlphabet (by decide : 2 ≤ 2)).indepNum := by
    have h := card_le_indepNum_conflictGraph dnaPairedAlphabet (by decide : 2 ≤ 2) hcert.1
    simpa [hcert.2] using h
  omega

/-- Joint non-vacuity witness confirming that all main structures and hypotheses
(`PairedAlphabet`, `IsDistinguished`, `DNAFSMEncoding`, `conflictGraph`, `IsMISILPFeasible`)
are simultaneously inhabited on concrete non-degenerate DNA objects with `|Σ| = 4` and `40`
optimal `(6, 4)` codewords. -/
theorem main_structures_nonvacuity :
    (Fintype.card DNABase = 4) ∧
    (IsDistinguished dnaPairedAlphabet (by decide : 4 ≤ 6) sym40 ∧ sym40.card = 40) ∧
    Nonempty (DNAFSMEncoding dnaPairedAlphabet (by decide : 4 ≤ 5) endsWithZeroFSM) ∧
    Nonempty (DNAFSMEncoding dnaPairedAlphabet (by decide : 4 ≤ 8) divBy5FSM) ∧
    (∃ x : ValidWord dnaPairedAlphabet (by decide : 4 ≤ 6) → ℤ,
      IsMISILPFeasible (conflictGraph dnaPairedAlphabet (by decide : 4 ≤ 6)) x ∧
        (∑ v, x v) = 40) := by
  refine ⟨card_dnaBase, sym40_isDistinguished_and_card, ⟨sec3Encoding⟩, ⟨divBy5Encoding⟩, ?_⟩
  obtain ⟨x, hx, hsum⟩ :=
    (misILP_optimum_eq_indepNum dnaPairedAlphabet (by decide : 4 ≤ 6)).2
  rw [indepNum_conflictGraph_6_4] at hsum
  exact ⟨x, hx, hsum⟩

end Papers.arxiv_2206_01926
