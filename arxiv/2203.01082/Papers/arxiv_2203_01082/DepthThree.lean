module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, Nikita Slezkin, "CNF Encodings of Parity", arXiv:2203.01082,
   https://arxiv.org/abs/2203.01082. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01082.Defs
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Parity CNFs, Upper Bounds, and Depth-3 Circuit Bridges

Formalizes Section 1.1 (upper bounds `eq:blocks`, `parity_cnf_encodings.tex:110-134`),
Section 2.2 (`lemma:detparity`, `parity_cnf_encodings.tex:209-218`), Section 2.3 (toy example
`eq:toyenc`, `parity_cnf_encodings.tex:233-238`), and Section 2.5 (the unnamed expansion lemma at
`parity_cnf_encodings.tex:437-456` and `lemma:circuit2encoding` at
`parity_cnf_encodings.tex:467-480`) of `arXiv:2203.01082`.

## Main results

* `Papers.arxiv_2203_01082.det_parity_cnf_lower`,
  `Papers.arxiv_2203_01082.det_parity_cnf_upper`,
  `Papers.arxiv_2203_01082.det_parity_cnf_min_size`: the minimum CNF size computing `PAR_n`
  (`n ≥ 1`) is `2 ^ (n - 1)` (`lemma:detparity`).
* `Papers.arxiv_2203_01082.exists_parity_cnf_encoding_blocks` and
  `Papers.arxiv_2203_01082.exists_parity_cnf_encoding_linear`: the block-partition CNF encodings
  achieving `m ≤ 4 (s + 1) 2 ^ (n / (s + 1))`, width `k ≤ 3 + n / (s + 1)`, and `m ≤ 4 n` for
  `s = n - 1` (`eq:blocks`).
* `Papers.arxiv_2203_01082.toyEncodingPar4_encodes`: verification of the 10-clause CNF encoding
  of `PAR_4` (`eq:toyenc`).
* `Papers.arxiv_2203_01082.encoding_to_sigma3_formula`,
  `Papers.arxiv_2203_01082.encoding_to_sigma3_circuit`: converting a CNF encoding into a
  `Σ₃(2 ^ s, m · 2 ^ s)`-formula and a `Σ₃(2 ^ s, m)`-circuit (`parity_cnf_encodings.tex:437-443`).
* `Papers.arxiv_2203_01082.sigma3_formula_to_encoding`,
  `Papers.arxiv_2203_01082.sigma3_circuit_to_encoding`: converting a `Σ₃(t, r)`-formula
  (resp. circuit) with `1 ≤ t` into a CNF encoding with `⌈log₂ t⌉` auxiliary variables and size
  at most `r` (resp. `r * t ≤ 2 * r * t`) (`lemma:circuit2encoding`).
-/

public section

namespace Papers.arxiv_2203_01082

open Finset Cslib Cslib.Logic.PL

/-! ### Exact size of deterministic CNFs computing parity (`lemma:detparity`) -/

/-- Exact clause count of `CNF.parityOnEq B c` when `B` is nonempty: `2 ^ (#B - 1)`. -/
private theorem length_parityOnEq_eq {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (hB : B.Nonempty) (c : Bool) : (CNF.parityOnEq B c).length = 2 ^ (#B - 1) := by
  rw [CNF.parityOnEq, List.length_map, length_toList]
  have heq : #{A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) ≠ c} =
      #{x : {i // i ∈ B} → Bool | parityOn univ x = !c} := by
    refine Finset.card_bij (fun A _ => fun i : {i // i ∈ B} => decide (i.1 ∈ A))
      (fun A hA => ?_) (fun A₁ hA₁ A₂ hA₂ h => ?_) (fun x hx => ?_)
    · obtain ⟨hsub, hne⟩ := mem_filter.1 hA
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hpar : parityOn (univ : Finset {i // i ∈ B}) (fun i => decide (i.1 ∈ A)) =
          parityOn B (fun i => decide (i ∈ A)) := by
        rw [parityOn_eq_sum, parityOn_eq_sum]
        exact Finset.sum_coe_sort B (fun i => decide (i ∈ A))
      rw [hpar]
      cases hval : parityOn B (fun i => decide (i ∈ A)) <;> cases c <;> simp_all
    · ext i
      by_cases hi : i ∈ B
      · have h' := congrFun h ⟨i, hi⟩
        simpa using h'
      · have h1 : i ∉ A₁ := fun hmem => hi (mem_powerset.1 (mem_filter.1 hA₁).1 hmem)
        have h2 : i ∉ A₂ := fun hmem => hi (mem_powerset.1 (mem_filter.1 hA₂).1 hmem)
        simp [h1, h2]
    · refine ⟨B.filter (fun i => if hi : i ∈ B then x ⟨i, hi⟩ = true else false), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
        have hpar : parityOn B (fun i =>
            decide (i ∈ B.filter fun i => if hi : i ∈ B then x ⟨i, hi⟩ = true else false)) =
            parityOn (univ : Finset {i // i ∈ B}) x := by
          rw [parityOn_eq_sum, parityOn_eq_sum, ← Finset.sum_coe_sort B]
          refine sum_congr rfl fun i _ => ?_
          simp [i.2]
        rw [hpar, (mem_filter.1 hx).2]
        cases c <;> simp
      · funext ⟨i, hi⟩
        simp [hi]
  rw [heq]
  have huniv : (univ : Finset {i // i ∈ B}).Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, hb⟩, mem_univ _⟩
  rw [card_filter_parityOn_eq huniv (!c), Fintype.card_coe]

/-- Lower bound of `lemma:detparity` (`parity_cnf_encodings.tex:209-218`): every CNF computing
`PAR_n` (`n ≥ 1`) has at least `2 ^ (n - 1)` clauses. Direct recall of
`Cslib.Logic.PL.CNF.two_pow_le_length_of_eval_eq_parity`. -/
theorem det_parity_cnf_lower {n : ℕ} (hn : 1 ≤ n) {φ : CNF (Fin n)}
    (hφ : ∀ x, φ.eval x = parity n x) : 2 ^ (n - 1) ≤ φ.length :=
  CNF.two_pow_le_length_of_eval_eq_parity hn hφ

/-- Upper bound of `lemma:detparity` (`parity_cnf_encodings.tex:209-218`): for every `n ≥ 1`, there
exists a CNF of size exactly `2 ^ (n - 1)` computing `PAR_n`. -/
theorem det_parity_cnf_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : CNF (Fin n), φ.length = 2 ^ (n - 1) ∧ ∀ x, φ.eval x = parity n x := by
  refine ⟨CNF.parityOnEq (univ : Finset (Fin n)) true, ?_, fun x => ?_⟩
  · have huniv : (univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, mem_univ _⟩
    rw [length_parityOnEq_eq huniv true, card_univ, Fintype.card_fin]
  · rw [Bool.eq_iff_iff, CNF.eval_parityOnEq_eq_true_iff]
    rfl

/-- `lemma:detparity` (`parity_cnf_encodings.tex:209-211`): the minimum size of a CNF computing
`PAR_n` (`n ≥ 1`) is `2 ^ (n - 1)`. -/
theorem det_parity_cnf_min_size {n : ℕ} (hn : 1 ≤ n) :
    sInf {m | ∃ φ : CNF (Fin n), φ.length = m ∧ ∀ x, φ.eval x = parity n x} = 2 ^ (n - 1) := by
  obtain ⟨φ₀, hlen, hφ₀⟩ := det_parity_cnf_upper hn
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨φ₀, hlen, hφ₀⟩
  · refine le_csInf ⟨2 ^ (n - 1), φ₀, hlen, hφ₀⟩ ?_
    rintro m ⟨φ, rfl, hφ⟩
    exact det_parity_cnf_lower hn hφ

/-! ### Block-partition upper bounds (`eq:blocks`) and toy example (`eq:toyenc`) -/

/-- Literal 10-clause CNF printed in `eq:toyenc` (`parity_cnf_encodings.tex:233-238`). Its last
two clauses `(\overline{x_4} ∨ y_2) ∧ (x_4 ∨ \overline{y_2})` enforce `x_4 = y_2`, so it encodes
`!parity 4` rather than `parity 4` (see `toyEncodingPar4Literal_not_encodes_parity`). -/
def toyEncodingPar4Literal : CNF (Fin 4 ⊕ Fin 2) :=
  let x₁ : Fin 4 ⊕ Fin 2 := Sum.inl 0
  let x₂ : Fin 4 ⊕ Fin 2 := Sum.inl 1
  let x₃ : Fin 4 ⊕ Fin 2 := Sum.inl 2
  let x₄ : Fin 4 ⊕ Fin 2 := Sum.inl 3
  let y₁ : Fin 4 ⊕ Fin 2 := Sum.inr 0
  let y₂ : Fin 4 ⊕ Fin 2 := Sum.inr 1
  [ [(x₁, true), (x₂, true), (y₁, false)],
    [(x₁, true), (x₂, false), (y₁, true)],
    [(x₁, false), (x₂, true), (y₁, true)],
    [(x₁, false), (x₂, false), (y₁, false)],
    [(y₁, true), (x₃, true), (y₂, false)],
    [(y₁, true), (x₃, false), (y₂, true)],
    [(y₁, false), (x₃, true), (y₂, true)],
    [(y₁, false), (x₃, false), (y₂, false)],
    [(x₄, false), (y₂, true)],
    [(x₄, true), (y₂, false)] ]

/-- The literal CNF in `eq:toyenc` (`parity_cnf_encodings.tex:233-238`) encodes `!parity 4`
(even parity) rather than `parity 4`. -/
theorem toyEncodingPar4Literal_encodes_not_parity :
    Encodes toyEncodingPar4Literal (fun x => !parity 4 x) := by
  rw [encodes_iff]
  intro x
  have hx : parity 4 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3) := by
    simp only [parity, parityOn_eq_sum, Fin.sum_univ_four]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  rw [hx]
  constructor
  · intro hpar
    refine ⟨fun j => if j.1 = 0 then x 0 ^^ x 1 else x 0 ^^ x 1 ^^ x 2, ?_⟩
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp_all [toyEncodingPar4Literal, CNF.eval, Clause.eval, Literal.eval]
  · rintro ⟨y, hy⟩
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp_all [toyEncodingPar4Literal, CNF.eval, Clause.eval, Literal.eval]

/-- Counterexample witnessing that the literal CNF in `eq:toyenc`
(`parity_cnf_encodings.tex:233-238`) does not encode `PAR_4`: the all-zero assignment
`(0, 0, 0, 0)` has `PAR_4 = false` yet satisfies `toyEncodingPar4Literal` with `y = (0, 0)`. -/
theorem toyEncodingPar4Literal_not_encodes_parity :
    ¬ Encodes toyEncodingPar4Literal (parity 4) := by
  intro hEnc
  have hsat : toyEncodingPar4Literal.eval (Sum.elim (fun _ => false) (fun _ => false)) = true := by
    decide
  have hpar : parity 4 (fun _ => false) = true := hEnc.eval_true hsat
  have hfalse : parity 4 (fun _ => false) = false := by decide
  exact Bool.false_ne_true (hfalse.symm.trans hpar)

/-- Repaired 10-clause CNF encoding of `PAR_4` with `2` auxiliary variables and clause width `3`
(correcting the final two clauses of `eq:toyenc` from `x_4 = y_2` to `x_4 ≠ y_2`). -/
def toyEncodingPar4 : CNF (Fin 4 ⊕ Fin 2) :=
  let x₁ : Fin 4 ⊕ Fin 2 := Sum.inl 0
  let x₂ : Fin 4 ⊕ Fin 2 := Sum.inl 1
  let x₃ : Fin 4 ⊕ Fin 2 := Sum.inl 2
  let x₄ : Fin 4 ⊕ Fin 2 := Sum.inl 3
  let y₁ : Fin 4 ⊕ Fin 2 := Sum.inr 0
  let y₂ : Fin 4 ⊕ Fin 2 := Sum.inr 1
  [ [(x₁, true), (x₂, true), (y₁, false)],
    [(x₁, true), (x₂, false), (y₁, true)],
    [(x₁, false), (x₂, true), (y₁, true)],
    [(x₁, false), (x₂, false), (y₁, false)],
    [(y₁, true), (x₃, true), (y₂, false)],
    [(y₁, true), (x₃, false), (y₂, true)],
    [(y₁, false), (x₃, true), (y₂, true)],
    [(y₁, false), (x₃, false), (y₂, false)],
    [(x₄, true), (y₂, true)],
    [(x₄, false), (y₂, false)] ]

/-- `toyEncodingPar4` has `10` clauses. -/
theorem toyEncodingPar4_length : toyEncodingPar4.length = 10 := by rfl

/-- Every clause of `toyEncodingPar4` has length at most `3`. -/
theorem toyEncodingPar4_width : ∀ c ∈ toyEncodingPar4, c.length ≤ 3 := by
  decide

/-- `toyEncodingPar4` encodes `PAR_4` (repaired `eq:toyenc`). -/
theorem toyEncodingPar4_encodes : Encodes toyEncodingPar4 (parity 4) := by
  rw [encodes_iff]
  intro x
  have hx : parity 4 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3) := by
    simp only [parity, parityOn_eq_sum, Fin.sum_univ_four]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  rw [hx]
  constructor
  · intro hpar
    refine ⟨fun j => if j.1 = 0 then x 0 ^^ x 1 else x 0 ^^ x 1 ^^ x 2, ?_⟩
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp_all [toyEncodingPar4, CNF.eval, Clause.eval, Literal.eval]
  · rintro ⟨y, hy⟩
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp_all [toyEncodingPar4, CNF.eval, Clause.eval, Literal.eval]

/-- The block-partition CNF encoding (`eq:blocks`, `parity_cnf_encodings.tex:110-134`):
for every `n ≥ 1` and `s : ℕ`, there exists a CNF encoding of `PAR_n` with `s` auxiliary
variables, at most `(s + 1) * 2 ^ (⌈n / (s + 1)⌉ + 1) ≤ 4 (s + 1) 2 ^ (n / (s + 1))` clauses,
and maximum clause width at most `2 + ⌈n / (s + 1)⌉ ≤ 3 + n / (s + 1)`. -/
theorem exists_parity_cnf_encoding_blocks {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ∃ φ : CNF (Fin n ⊕ Fin s),
      Encodes φ (parity n) ∧
      φ.length ≤ (s + 1) * 2 ^ ((n + s) / (s + 1) + 1) ∧
      (φ.length : ℝ) ≤ 4 * (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ∧
      (∀ c ∈ φ, c.length ≤ 2 + (n + s) / (s + 1)) ∧
      (∀ c ∈ φ, (c.length : ℝ) ≤ 3 + (n : ℝ) / (s + 1 : ℝ)) := by
  set q := (n + s) / (s + 1)
  have hs1 : 0 < s + 1 := Nat.succ_pos s
  -- Partition `Fin n` into `s + 1` blocks by residue modulo `s + 1`, each of size `≤ q`.
  let X : Fin (s + 1) → Finset (Fin n) := fun j => univ.filter fun i => i.val % (s + 1) = j.val
  have hXcard (j : Fin (s + 1)) : #(X j) ≤ q := by
    have hinj : Set.InjOn (fun i : Fin n => (⟨i.val / (s + 1), by
        have hlt : i.val < n := i.isLt
        have h1 : i.val / (s + 1) < (n + s) / (s + 1) + 1 := by
          have : i.val ≤ n - 1 := by omega
          have hdiv : i.val / (s + 1) ≤ (n - 1) / (s + 1) := Nat.div_le_div_right this
          have hle : (n - 1) / (s + 1) < (n + s) / (s + 1) := by
            have : (n - 1) + (s + 1) = n + s := by omega
            rw [← this, Nat.add_div_right _ hs1]
            omega
          omega
        have : i.val / (s + 1) < q := by
          have hle : i.val + 1 ≤ n := i.isLt
          have hsub : i.val ≤ n - 1 := by omega
          have hdiv : i.val / (s + 1) ≤ (n - 1) / (s + 1) := Nat.div_le_div_right hsub
          have hadd : (n - 1) + (s + 1) = n + s := by omega
          rw [show q = (n + s) / (s + 1) from rfl, ← hadd, Nat.add_div_right _ hs1]
          omega
        exact this⟩ : Fin q)) (X j) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hdiv : i₁.val / (s + 1) = i₂.val / (s + 1) := Fin.mk.inj heq
      have hmod₁ : i₁.val % (s + 1) = j.val := (mem_filter.1 hi₁).2
      have hmod₂ : i₂.val % (s + 1) = j.val := (mem_filter.1 hi₂).2
      exact Fin.ext (by
        rw [← Nat.div_add_mod i₁.val (s + 1), ← Nat.div_add_mod i₂.val (s + 1),
          hdiv, hmod₁, hmod₂])
    exact (card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj).trans_eq (Fintype.card_fin q)
  have hXdisj : ((univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint X := by
    intro j₁ _ j₂ _ hne
    refine disjoint_left.2 fun i hi₁ hi₂ => hne (Fin.ext ?_)
    exact (mem_filter.1 hi₁).2.symm.trans (mem_filter.1 hi₂).2
  have hXunion : (univ : Finset (Fin (s + 1))).biUnion X = univ := by
    refine eq_univ_of_forall fun i => mem_biUnion.2 ⟨⟨i.val % (s + 1), Nat.mod_lt _ hs1⟩,
      mem_univ _, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  -- For each block `j : Fin (s + 1)`, define the variable set `B j` and target parity `tgt j`:
  -- `j = 0` (when `s = 0`): `X 0`, target `true`
  -- `j = 0` (when `s ≥ 1`): `X 0 ∪ {y_0}`, target `false`
  -- `0 < j < s`: `X j ∪ {y_{j-1}, y_j}`, target `false`
  -- `j = s` (when `s ≥ 1`): `X s ∪ {y_{s-1}}`, target `true`.
  let auxOf (j : Fin (s + 1)) : Finset (Fin s) :=
    (if h1 : j.val < s then {⟨j.val, h1⟩} else ∅) ∪
    (if h2 : 0 < j.val then {⟨j.val - 1, by omega⟩} else ∅)
  let B (j : Fin (s + 1)) : Finset (Fin n ⊕ Fin s) :=
    (X j).image Sum.inl ∪ (auxOf j).image Sum.inr
  let tgt (j : Fin (s + 1)) : Bool := decide (j.val = s)
  let φ : CNF (Fin n ⊕ Fin s) :=
    (List.finRange (s + 1)).flatMap fun j => CNF.parityOnEq (B j) (tgt j)
  have hBcard (j : Fin (s + 1)) : #(B j) ≤ q + 2 := by
    have haux : #(auxOf j) ≤ 2 := by
      dsimp only [auxOf]
      refine (card_union_le _ _).trans ?_
      have ha : #(if h1 : j.val < s then ({⟨j.val, h1⟩} : Finset (Fin s)) else ∅) ≤ 1 := by
        split_ifs <;> simp
      have hb : #(if h2 : 0 < j.val then
          ({⟨j.val - 1, by omega⟩} : Finset (Fin s)) else ∅) ≤ 1 := by
        split_ifs <;> simp
      omega
    calc #(B j) ≤ #((X j).image Sum.inl) + #((auxOf j).image Sum.inr) := card_union_le _ _
      _ ≤ #(X j) + #(auxOf j) := add_le_add card_image_le card_image_le
      _ ≤ q + 2 := add_le_add (hXcard j) haux
  have hBne (j : Fin (s + 1)) : (B j).Nonempty := by
    by_cases hs0 : s = 0
    · subst hs0
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      refine ⟨Sum.inl ⟨0, by omega⟩, mem_union_left _ (mem_image.2 ⟨⟨0, by omega⟩, ?_, rfl⟩)⟩
      simp [X]
    · by_cases hlt : j.val < s
      · exact ⟨Sum.inr ⟨j.val, hlt⟩, mem_union_right _ (mem_image.2 ⟨_,
          mem_union_left _ (by simp [hlt]), rfl⟩)⟩
      · have hpos : 0 < j.val := by omega
        exact ⟨Sum.inr ⟨j.val - 1, by omega⟩, mem_union_right _ (mem_image.2 ⟨_,
          mem_union_right _ (by simp [hpos]), rfl⟩)⟩
  have hparB (j : Fin (s + 1)) (x : BitString n) (y : BitString s) :
      parityOn (B j) (Sum.elim x y) =
        (parityOn (X j) x ^^
          (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) ^^
          (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) := by
    have hdisj : Disjoint ((X j).image Sum.inl) ((auxOf j).image Sum.inr) := by
      refine disjoint_left.2 fun v hv1 hv2 => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv1
      obtain ⟨k, -, h⟩ := mem_image.1 hv2
      cases h
    rw [parityOn_union hdisj]
    have hL : parityOn ((X j).image Sum.inl) (Sum.elim x y) = parityOn (X j) x := by
      rw [parityOn_eq_sum, parityOn_eq_sum, sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      rfl
    have hR : parityOn ((auxOf j).image Sum.inr) (Sum.elim x y) =
        ((if h1 : j.val < s then y ⟨j.val, h1⟩ else false) ^^
         (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) := by
      rw [parityOn_eq_sum, sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      simp only [Sum.elim_inr]
      rw [← parityOn_eq_sum]
      dsimp only [auxOf]
      have hdisjA : Disjoint
          (if h1 : j.val < s then ({⟨j.val, h1⟩} : Finset (Fin s)) else ∅)
          (if h2 : 0 < j.val then ({⟨j.val - 1, by omega⟩} : Finset (Fin s)) else ∅) := by
        split_ifs with h1 h2
        · refine disjoint_singleton.2 ?_
          intro heq
          have := Fin.mk.inj heq
          omega
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
      rw [parityOn_union hdisjA]
      split_ifs with h1 h2 <;> simp [parityOn_singleton, parityOn_empty]
    rw [hL, hR]
    cases parityOn (X j) x <;>
      cases (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) <;>
      cases (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false) <;> rfl
  have hEnc : Encodes φ (parity n) := by
    rw [encodes_iff]
    intro x
    have htotal : parity n x =
        parityOn (univ : Finset (Fin (s + 1))) (fun j => parityOn (X j) x) := by
      change parityOn univ x = _
      rw [← hXunion, parityOn_biUnion hXdisj]
    simp only [φ, CNF.eval_flatMap_eq_true_iff]
    constructor
    · intro hpar
      -- Set `y k = parityOn (X 0) x ^^ ... ^^ parityOn (X k) x`
      let y : BitString s := fun k =>
        parityOn (univ.filter fun j : Fin (s + 1) => j.val ≤ k.val) (fun j => parityOn (X j) x)
      refine ⟨y, fun j _ => ?_⟩
      rw [CNF.eval_parityOnEq_eq_true_iff, hparB]
      -- Compute prefix parities
      have hy_step (m : ℕ) (hm : m < s) :
          y ⟨m, hm⟩ = (parityOn (X ⟨m, by omega⟩) x ^^
            (if h2 : 0 < m then y ⟨m - 1, by omega⟩ else false)) := by
        dsimp only [y]
        by_cases h2 : 0 < m
        · have hun : (univ.filter fun r : Fin (s + 1) => r.val ≤ m) =
              insert ⟨m, by omega⟩ (univ.filter fun r : Fin (s + 1) => r.val ≤ m - 1) := by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨m, by omega⟩ : Fin (s + 1)) ∉
              (univ.filter fun r : Fin (s + 1) => r.val ≤ m - 1) := by
            simp only [mem_filter, mem_univ, true_and]; omega
          rw [hun, parityOn_insert hnot, dite_eq_left h2]
        · have hm0 : m = 0 := by omega
          subst hm0
          have hsing : (univ.filter fun r : Fin (s + 1) => r.val ≤ 0) = {⟨0, by omega⟩} := by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
          rw [hsing, parityOn_singleton, dite_eq_right h2, Bool.xor_false]
      by_cases h1 : j.val < s
      · have hstep := hy_step j.val h1
        have hjmk : (⟨j.val, by omega⟩ : Fin (s + 1)) = j := Fin.ext rfl
        rw [hjmk] at hstep
        simp only [tgt, show j.val ≠ s by omega, decide_false, h1, ↓reduceDIte]
        rw [hstep]
        cases parityOn (X j) x <;>
          cases (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false) <;> rfl
      · have hjs : j.val = s := by omega
        have htgt_j : tgt j = true := by simp [tgt, hjs]
        rw [htgt_j, dite_eq_right h1, Bool.xor_false]
        by_cases h2 : 0 < j.val
        · rw [dite_eq_left h2]
          have hun : (univ : Finset (Fin (s + 1))) =
              insert j (univ.filter fun r : Fin (s + 1) => r.val ≤ j.val - 1) := by
            ext r; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]
            omega
          have hnot : j ∉ (univ.filter fun r : Fin (s + 1) => r.val ≤ j.val - 1) := by
            simp only [mem_filter, mem_univ, true_and]; omega
          rw [htotal, hun, parityOn_insert hnot] at hpar
          exact hpar
        · have hs0 : s = 0 := by omega
          rw [dite_eq_right h2, Bool.xor_false]
          have hun : (univ : Finset (Fin (s + 1))) = {j} := by
            ext r; simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff]; omega
          rw [htotal, hun, parityOn_singleton] at hpar
          exact hpar
    · rintro ⟨y, hy⟩
      -- Sum all `s + 1` equations in `Bool` (XOR) to cancel every `y k`!
      have heq (j : Fin (s + 1)) :
          (parityOn (X j) x ^^
            (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) ^^
            (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) = tgt j := by
        have h := hy j (List.mem_finRange j)
        rw [CNF.eval_parityOnEq_eq_true_iff, hparB] at h
        exact h
      have hsum : ∑ j : Fin (s + 1), parityOn (X j) x =
          ∑ j : Fin (s + 1), tgt j := by
        have h1 : (∑ j : Fin (s + 1), (if h1 : j.val < s then y ⟨j.val, h1⟩ else false)) =
            ∑ j : Fin (s + 1), (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
            Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos]
          exact add_comm _ _
        have h2 : ∑ j : Fin (s + 1), (parityOn (X j) x +
            (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) +
            (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) =
            ∑ j : Fin (s + 1), tgt j :=
          sum_congr rfl fun j _ => heq j
        simp only [sum_add_distrib, h1, add_assoc] at h2
        have hcancel : ∀ a b : Bool, a + (b + b) = a := by decide
        simpa [hcancel] using h2
      have htgt : (∑ j : Fin (s + 1), tgt j) = true := by
        rw [Fin.sum_univ_castSucc]
        have h0 : ∑ j : Fin s, tgt j.castSucc = 0 := by
          refine sum_eq_zero fun j _ => ?_
          simp only [tgt, Fin.val_castSucc, show j.val ≠ s by omega, decide_false]; rfl
        rw [h0, zero_add]
        simp [tgt]
      rw [htotal, parityOn_eq_sum, hsum, htgt]
  -- Clause count and width bounds
  have hlen_nat : φ.length ≤ (s + 1) * 2 ^ (q + 1) := by
    have hclause (j : Fin (s + 1)) : (CNF.parityOnEq (B j) (tgt j)).length ≤ 2 ^ (q + 1) := by
      rw [length_parityOnEq_eq (hBne j)]
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_of_le_add (hBcard j))
    have hsum_le : ∀ l : List (Fin (s + 1)),
        (l.map fun j => (CNF.parityOnEq (B j) (tgt j)).length).sum ≤ l.length * 2 ^ (q + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hj := hclause j
        have : (l.length + 1) * 2 ^ (q + 1) = 2 ^ (q + 1) + l.length * 2 ^ (q + 1) := by ring
        omega
    rw [show φ.length = ((List.finRange (s + 1)).map
        fun j => (CNF.parityOnEq (B j) (tgt j)).length).sum by simp [φ, List.length_flatMap]]
    simpa only [List.length_finRange] using hsum_le (List.finRange (s + 1))
  have hq_real : (q : ℝ) ≤ (n : ℝ) / (s + 1 : ℝ) + 1 := by
    have hmul : q * (s + 1) ≤ n + s := Nat.div_mul_le_self (n + s) (s + 1)
    have hmul' : (q : ℝ) * (s + 1 : ℝ) ≤ (n : ℝ) + (s : ℝ) := by exact_mod_cast hmul
    have hpos : (0 : ℝ) < s + 1 := by positivity
    rw [← mul_le_mul_iff_left₀ hpos]
    have hdiv : ((n : ℝ) / (s + 1 : ℝ) + 1) * (s + 1 : ℝ) = (n : ℝ) + (s + 1 : ℝ) := by
      field_simp
    linarith
  have hlen_real : (φ.length : ℝ) ≤ 4 * (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
    have h1 : (φ.length : ℝ) ≤ (s + 1 : ℝ) * (2 : ℝ) ^ (q + 1) := by exact_mod_cast hlen_nat
    have h2 : (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ ((q : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have h3 : (2 : ℝ) ^ ((q : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ) + 2) := by
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ) + 2) = 4 * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
      rw [Real.rpow_add two_pos]; norm_num; ring
    calc (φ.length : ℝ) ≤ (s + 1 : ℝ) * (2 : ℝ) ^ (q + 1) := h1
      _ = (s + 1 : ℝ) * (2 : ℝ) ^ ((q : ℝ) + 1) := by rw [h2]
      _ ≤ (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ) + 2) := by gcongr
      _ = 4 * (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by rw [h4]; ring
  have hwidth_nat : ∀ c ∈ φ, c.length ≤ 2 + q := by
    intro c hc
    obtain ⟨j, -, hc'⟩ := List.mem_flatMap.1 hc
    rw [CNF.length_of_mem_parityOnEq hc']
    have := hBcard j; omega
  have hwidth_real : ∀ c ∈ φ, (c.length : ℝ) ≤ 3 + (n : ℝ) / (s + 1 : ℝ) := by
    intro c hc
    have h1 : (c.length : ℝ) ≤ 2 + (q : ℝ) := by exact_mod_cast hwidth_nat c hc
    linarith
  exact ⟨φ, hEnc, hlen_nat, hlen_real, hwidth_nat, hwidth_real⟩

/-- Unlimited non-determinism upper bound (`parity_cnf_encodings.tex:133`): for every `n ≥ 1`,
`PAR_n` has a CNF encoding with `n - 1` auxiliary variables, at most `4 * n` clauses, and
maximum clause width at most `3`. -/
theorem exists_parity_cnf_encoding_linear {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : CNF (Fin n ⊕ Fin (n - 1)),
      Encodes φ (parity n) ∧ φ.length ≤ 4 * n ∧ ∀ c ∈ φ, c.length ≤ 3 := by
  obtain ⟨φ, hEnc, hlen, -, hwidth, -⟩ := exists_parity_cnf_encoding_blocks hn (n - 1)
  have hsn : n - 1 + 1 = n := by omega
  have hq : (n + (n - 1)) / (n - 1 + 1) = 1 := by
    rw [hsn]
    have : n + (n - 1) = n * 1 + (n - 1) := by omega
    rw [this, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt (by omega : n - 1 < n)]
  rw [hq] at hlen hwidth
  rw [hsn] at hlen
  refine ⟨φ, hEnc, ?_, fun c hc => ?_⟩
  · simpa [Nat.mul_comm] using hlen
  · exact (hwidth c hc).trans (by omega)

/-! ### CNF encodings to depth-3 formulas and circuits (`parity_cnf_encodings.tex:437-456`) -/

/-- Unnamed lemma, formula part (`parity_cnf_encodings.tex:437-443`): a CNF encoding of size `m`
with `s` auxiliary variables yields a `Σ₃(2 ^ s, m · 2 ^ s)`-formula computing the same function. -/
theorem encoding_to_sigma3_formula {n s m : ℕ} {f : BooleanFunction n}
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ f) (hm : φ.length ≤ m) :
    ∃ F : Sigma3Formula n,
      (∀ x, F.eval x = f x) ∧ F.andCount ≤ 2 ^ s ∧ F.orCount ≤ m * 2 ^ s := by
  refine ⟨expandAux φ, eval_expandAux_of_encodes hEnc, (andCount_expandAux φ).le, ?_⟩
  exact (orCount_expandAux_le φ).trans (Nat.mul_le_mul_right _ hm)

/-- Unnamed lemma, circuit part (`parity_cnf_encodings.tex:437-443`): a CNF encoding of size `m`
with `s` auxiliary variables yields a `Σ₃(2 ^ s, m)`-circuit computing the same function. -/
theorem encoding_to_sigma3_circuit {n s m : ℕ} {f : BooleanFunction n}
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ f) (hm : φ.length ≤ m) :
    ∃ C : Sigma3Circuit n,
      (∀ x, C.eval x = f x) ∧ C.numAnds ≤ 2 ^ s ∧ C.numClauses ≤ m := by
  let ys : List (BitString s) := (univ : Finset (BitString s)).toList
  have hys_len : ys.length = 2 ^ s := by
    dsimp only [ys]
    rw [length_toList, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let C : Sigma3Circuit n := {
    numClauses := φ.length
    clauses := fun k => clauseStripAux (φ.get k)
    numAnds := ys.length
    andGates := fun j => univ.filter fun k : Fin φ.length => !clauseSatByAux (φ.get k) (ys.get j)
  }
  refine ⟨C, fun x => ?_, by simp [C, hys_len], hm⟩
  rw [Bool.eq_iff_iff, Sigma3Circuit.eval_eq_true_iff, encodes_iff.1 hEnc x]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨ys.get j, (CNF.eval_eq_true_iff _ φ).2 fun c hc => ?_⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem hc
    rw [clause_eval_sum_elim_iff]
    by_cases hsat : clauseSatByAux (φ.get k) (ys.get j) = true
    · exact Or.inl hsat
    · refine Or.inr (hj k (mem_filter.2 ⟨mem_univ k, ?_⟩))
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 hsat
  · rintro ⟨y, hy⟩
    have hy_mem : y ∈ ys := mem_toList.2 (mem_univ y)
    obtain ⟨j, hj_eq⟩ := List.get_of_mem hy_mem
    refine ⟨j, fun k hk => ?_⟩
    have hunsat : clauseSatByAux (φ.get k) (ys.get j) = false := by
      have := (mem_filter.1 hk).2
      simpa using this
    have hsat := (CNF.eval_eq_true_iff _ φ).1 hy (φ.get k) (List.get_mem φ k)
    rw [← hj_eq, clause_eval_sum_elim_iff] at hsat
    rcases hsat with hs | hstrip
    · exact absurd (hunsat.symm.trans hs) Bool.false_ne_true
    · exact hstrip

/-! ### Depth-3 formulas and circuits to CNF encodings (`lemma:circuit2encoding`) -/

/-- Prefix-free subcube partition of `{0, 1} ^ s` into `t` subcubes (`1 ≤ t ≤ 2 ^ s`): each
`i : Fin t` receives a clause `subcubeLits s t ht hts i : Clause (Fin s)` such that every
`y : BitString s` falsifies `subcubeLits s t ht hts i` for a unique `i : Fin t`. -/
private def subcubeLits :
    (s t : ℕ) → (1 ≤ t) → (t ≤ 2 ^ s) → Fin t → Clause (Fin s)
  | 0, _, _, _, _ => []
  | s + 1, t, ht, hts, i =>
    if h1 : t = 1 then
      []
    else
      let t₀ := t / 2
      let t₁ := t - t / 2
      have ht₀_ge : 1 ≤ t₀ := by omega
      have ht₁_ge : 1 ≤ t₁ := by omega
      have ht₀_le : t₀ ≤ 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      have ht₁_le : t₁ ≤ 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      if hi : i.val < t₀ then
        (Fin.last s, true) ::
          (subcubeLits s t₀ ht₀_ge ht₀_le ⟨i.val, hi⟩).relabel Fin.castSucc
      else
        (Fin.last s, false) ::
          (subcubeLits s t₁ ht₁_ge ht₁_le ⟨i.val - t₀, by omega⟩).relabel Fin.castSucc

/-- For every assignment `y : BitString s`, there is a unique index `i : Fin t` whose subcube
clause `subcubeLits s t ht hts i` evaluates to `false` under `y`. -/
private theorem existsUnique_subcubeLits_eval_false :
    ∀ (s t : ℕ) (ht : 1 ≤ t) (hts : t ≤ 2 ^ s) (y : BitString s),
      ∃! i : Fin t, (subcubeLits s t ht hts i).eval y = false
  | 0, t, ht, hts, y => by
    have ht1 : t = 1 := by simp at hts; omega
    subst ht1
    refine ⟨0, rfl, fun i _ => Fin.eq_zero i⟩
  | s + 1, t, ht, hts, y => by
    by_cases h1 : t = 1
    · subst h1
      refine ⟨0, by simp [subcubeLits, Clause.eval_nil], fun i _ => Fin.eq_zero i⟩
    · have ht₀_ge : 1 ≤ t / 2 := by omega
      have ht₁_ge : 1 ≤ t - t / 2 := by omega
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      have ht₀_le : t / 2 ≤ 2 ^ s := by omega
      have ht₁_le : t - t / 2 ≤ 2 ^ s := by omega
      cases hlast : y (Fin.last s) with
      | false =>
        obtain ⟨i₀, hi₀, huniq⟩ :=
          existsUnique_subcubeLits_eval_false s (t / 2) ht₀_ge ht₀_le (y ∘ Fin.castSucc)
        refine ⟨⟨i₀.val, by omega⟩, ?_, ?_⟩
        · have hi₀lt : i₀.val < t / 2 := i₀.isLt
          have hfin : (⟨i₀.val, hi₀lt⟩ : Fin (t / 2)) = i₀ := Fin.eta i₀ hi₀lt
          unfold subcubeLits
          simp only [h1, ↓reduceDIte, hi₀lt, hfin, Clause.eval_cons, Literal.eval_mk,
            hlast, Clause.eval_relabel, hi₀]
          rfl
        · intro j hj
          by_cases hjlt : j.val < t / 2
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk,
              hlast, Clause.eval_relabel] at hj
            have hsub : (subcubeLits s (t / 2) ht₀_ge ht₀_le ⟨j.val, hjlt⟩).eval
                (y ∘ Fin.castSucc) = false := by
              simpa using hj
            have heq : (⟨j.val, hjlt⟩ : Fin (t / 2)) = i₀ := huniq ⟨j.val, hjlt⟩ hsub
            exact Fin.ext (show j.val = i₀.val from congrArg Fin.val heq)
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk, hlast] at hj
            simp at hj
      | true =>
        obtain ⟨i₁, hi₁, huniq⟩ :=
          existsUnique_subcubeLits_eval_false s (t - t / 2) ht₁_ge ht₁_le (y ∘ Fin.castSucc)
        refine ⟨⟨t / 2 + i₁.val, by omega⟩, ?_, ?_⟩
        · have hnotlt : ¬ (t / 2 + i₁.val < t / 2) := by omega
          have hsub_eq : (⟨t / 2 + i₁.val - t / 2, by omega⟩ : Fin (t - t / 2)) = i₁ :=
            Fin.ext (by dsimp; omega)
          unfold subcubeLits
          simp only [h1, ↓reduceDIte, hnotlt, hsub_eq, Clause.eval_cons, Literal.eval_mk,
            hlast, Clause.eval_relabel, hi₁]
          rfl
        · intro j hj
          by_cases hjlt : j.val < t / 2
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk, hlast] at hj
            simp at hj
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk,
              hlast, Clause.eval_relabel] at hj
            have hsub : (subcubeLits s (t - t / 2) ht₁_ge ht₁_le ⟨j.val - t / 2, by omega⟩).eval
                (y ∘ Fin.castSucc) = false := by
              simpa using hj
            have heq := huniq ⟨j.val - t / 2, by omega⟩ hsub
            have hval : j.val - t / 2 = i₁.val := congrArg Fin.val heq
            exact Fin.ext (by dsimp; omega)

/-- Every index `i : Fin t` has at least one assignment `y : BitString s` falsifying
`subcubeLits s t ht hts i`. -/
private theorem exists_subcubeLits_eval_false :
    ∀ (s t : ℕ) (ht : 1 ≤ t) (hts : t ≤ 2 ^ s) (i : Fin t),
      ∃ y : BitString s, (subcubeLits s t ht hts i).eval y = false
  | 0, _, _, _, _ => ⟨fun k => k.elim0, rfl⟩
  | s + 1, t, ht, hts, i => by
    by_cases h1 : t = 1
    · subst h1
      exact ⟨fun _ => false, by simp [subcubeLits, Clause.eval_nil]⟩
    · have ht₀_ge : 1 ≤ t / 2 := by omega
      have ht₁_ge : 1 ≤ t - t / 2 := by omega
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      have ht₀_le : t / 2 ≤ 2 ^ s := by omega
      have ht₁_le : t - t / 2 ≤ 2 ^ s := by omega
      by_cases hi : i.val < t / 2
      · obtain ⟨y', hy'⟩ := exists_subcubeLits_eval_false s (t / 2) ht₀_ge ht₀_le ⟨i.val, hi⟩
        refine ⟨Fin.snoc y' false, ?_⟩
        have hcomp : Fin.snoc (α := fun _ => Bool) y' false ∘ Fin.castSucc = y' := by
          funext k; simp
        unfold subcubeLits
        simp only [h1, ↓reduceDIte, hi, Clause.eval_cons, Literal.eval_mk,
          Fin.snoc_last, Clause.eval_relabel, hcomp, hy']
        rfl
      · obtain ⟨y', hy'⟩ :=
          exists_subcubeLits_eval_false s (t - t / 2) ht₁_ge ht₁_le ⟨i.val - t / 2, by omega⟩
        refine ⟨Fin.snoc y' true, ?_⟩
        have hcomp : Fin.snoc (α := fun _ => Bool) y' true ∘ Fin.castSucc = y' := by
          funext k; simp
        unfold subcubeLits
        simp only [h1, ↓reduceDIte, hi, Clause.eval_cons, Literal.eval_mk,
          Fin.snoc_last, Clause.eval_relabel, hcomp, hy']
        rfl

/-- `lemma:circuit2encoding`, formula part (`parity_cnf_encodings.tex:467-476`):
a `Σ₃(t, r)`-formula (with `1 ≤ F.andCount ≤ t` and `F.orCount ≤ r`) computing `f` yields a CNF
encoding of `f` with `⌈log₂ t⌉` (`Nat.clog 2 t`) auxiliary variables and at most `r` clauses. -/
theorem sigma3_formula_to_encoding {n t r : ℕ} {f : BooleanFunction n}
    {F : Sigma3Formula n} (hF : ∀ x, F.eval x = f x)
    (hpos : 1 ≤ F.andCount) (ht : F.andCount ≤ t) (hr : F.orCount ≤ r) :
    ∃ φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)),
      Encodes φ f ∧ φ.length ≤ r := by
  set s := Nat.clog 2 t
  have hpos' : 1 ≤ F.length := by rwa [← F.andCount_eq_length]
  have hts : F.length ≤ 2 ^ s :=
    (F.andCount_eq_length.symm ▸ ht).trans (Nat.le_pow_clog (by omega : 1 < 2) t)
  let tag : Fin F.length → Clause (Fin s) := subcubeLits s F.length hpos' hts
  let φ : CNF (Fin n ⊕ Fin s) :=
    (List.finRange F.length).flatMap fun i =>
      (F.get i).map fun c => c.relabel Sum.inl ++ (tag i).relabel Sum.inr
  refine ⟨φ, ?_, ?_⟩
  · rw [encodes_iff]
    intro x
    rw [← hF x, Sigma3Formula.eval_eq_true_iff]
    constructor
    · rintro ⟨ψ, hψ, hψx⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hψ
      obtain ⟨y, hy⟩ := exists_subcubeLits_eval_false s F.length hpos' hts i
      obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_subcubeLits_eval_false s F.length hpos' hts y
      have hii₀ : i = i₀ := huniq i hy
      refine ⟨y, (CNF.eval_flatMap_eq_true_iff _ _ _).2 fun j _ => ?_⟩
      rw [CNF.eval_map_eq_true_iff]
      intro c hc
      rw [Clause.eval_eq_true_iff]
      by_cases hji : j = i
      · subst hji
        obtain ⟨l, hl, hlv⟩ :=
          (Clause.eval_eq_true_iff x c).1 ((CNF.eval_eq_true_iff x _).1 hψx c hc)
        exact ⟨(Sum.inl l.1, l.2), List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩), hlv⟩
      · have htrue : (tag j).eval y = true := by
          by_contra hne
          have hfj : (tag j).eval y = false := Bool.eq_false_iff.2 hne
          exact hji ((huniq j hfj).trans hii₀.symm)
        obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff y (tag j)).1 htrue
        exact ⟨(Sum.inr l.1, l.2), List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩), hlv⟩
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi, -⟩ := existsUnique_subcubeLits_eval_false s F.length hpos' hts y
      refine ⟨F.get i, List.get_mem F i, (CNF.eval_eq_true_iff x _).2 fun c hc => ?_⟩
      have hci := (CNF.eval_map_eq_true_iff _ _ _).1
        ((CNF.eval_flatMap_eq_true_iff _ _ _).1 hy i (List.mem_finRange i)) c hc
      obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff _ _).1 hci
      rcases List.mem_append.1 hl with hL | hR
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hL
        exact (Clause.eval_eq_true_iff x c).2 ⟨l', hl', hlv⟩
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hR
        have htrue : (tag i).eval y = true := (Clause.eval_eq_true_iff y (tag i)).2 ⟨l', hl', hlv⟩
        exact absurd (hi.symm.trans htrue) Bool.false_ne_true
  · have hlen : φ.length = F.orCount := by
      rw [F.orCount_eq_sum]
      simp only [φ, List.length_flatMap, List.length_map]
      have hmap : (List.finRange F.length).map (fun i => (F.get i).length) = F.map List.length := by
        rw [← List.ofFn_eq_map]
        change List.ofFn (List.length ∘ F.get) = F.map List.length
        rw [← List.map_ofFn, List.ofFn_get]
      rw [hmap]
    exact hlen.le.trans hr

/-- `lemma:circuit2encoding`, circuit part (`parity_cnf_encodings.tex:467-480`):
a `Σ₃(t, r)`-circuit (with `1 ≤ C.numAnds ≤ t` and `C.numClauses ≤ r`) computing `f` yields a CNF
encoding of `f` with `⌈log₂ t⌉` (`Nat.clog 2 t`) auxiliary variables and at most `r * t`
(hence at most `2 * r * t`) clauses. -/
theorem sigma3_circuit_to_encoding {n t r : ℕ} {f : BooleanFunction n}
    {C : Sigma3Circuit n} (hC : ∀ x, C.eval x = f x)
    (hpos : 1 ≤ C.numAnds) (ht : C.numAnds ≤ t) (hr : C.numClauses ≤ r) :
    ∃ φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)),
      Encodes φ f ∧ φ.length ≤ r * t ∧ φ.length ≤ 2 * r * t := by
  have hF : ∀ x, C.toFormula.eval x = f x := fun x => (C.eval_toFormula x).trans (hC x)
  have hpos' : 1 ≤ C.toFormula.andCount := by rwa [C.andCount_toFormula]
  have ht' : C.toFormula.andCount ≤ t := by rwa [C.andCount_toFormula]
  have hr' : C.toFormula.orCount ≤ r * t := by
    calc C.toFormula.orCount ≤ C.numAnds * C.numClauses := C.orCount_toFormula_le
      _ ≤ t * r := Nat.mul_le_mul ht hr
      _ = r * t := Nat.mul_comm t r
  obtain ⟨φ, hEnc, hlen⟩ := sigma3_formula_to_encoding hF hpos' ht' hr'
  have hle2 : r * t ≤ 2 * r * t := by
    calc r * t = 1 * (r * t) := (Nat.one_mul _).symm
      _ ≤ 2 * (r * t) := Nat.mul_le_mul_right (r * t) (by omega)
      _ = 2 * r * t := (Nat.mul_assoc 2 r t).symm
  exact ⟨φ, hEnc, hlen, hlen.trans hle2⟩

end Papers.arxiv_2203_01082
