module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.ResolutionPrelims
public import CslibFrontier.Logics.Propositional.CNF.Compact
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Width Hard Formulas (Section 3, Theorem 6)

This module formalizes the Atserias-Müller / Garlík / de Rezende et al. style reduction
from SAT to distinguishing small block-width-2 resolution refutations from formulas
requiring large resolution block-width (Theorem 6 of Section 3).

## Main Results

- `not_refutableInBlockWidth_of_duplicatorFamily`: Atserias-Dalmau style Duplicator
  game characterization for resolution block-width lower bounds.
- `amFormula`: the layered refutation-search formula with uniform blocks of size `ℓ`.
- `amFormula_refutable_of_satisfiable`: if `φ` is satisfiable, `amFormula` has a
  polynomial-size resolution refutation of block-width at most `2`.
- `amFormula_not_refutableInBlockWidth_of_unsat`: if `φ` is unsatisfiable, `amFormula`
  has no resolution refutation of block-width at most `b`.
- `theorem6_blockWidth_hardness`: Theorem 6 for any `c ≥ 2`.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL

/-! ### Part 1: Block-Width Duplicator Game -/

section DuplicatorGame

variable {V ι : Type*} [DecidableEq ι]

/-- A partial block assignment assigns a total Boolean assignment to each block in its domain. -/
@[expose] def BlockAssign (V ι : Type*) := ι → Option (V → Bool)

/-- The set of blocks assigned by a partial block assignment `ρ`. -/
@[expose] def BlockAssign.dom [Fintype ι] (ρ : BlockAssign V ι) : Finset ι :=
  Finset.univ.filter fun t => (ρ t).isSome

omit [DecidableEq ι] in
@[simp] theorem BlockAssign.mem_dom [Fintype ι] (ρ : BlockAssign V ι) (t : ι) :
    t ∈ ρ.dom ↔ (ρ t).isSome = true := by
  simp [BlockAssign.dom]

/-- Restrict a partial block assignment `ρ` to a finite set of blocks `S`. -/
@[expose] def BlockAssign.restrict (ρ : BlockAssign V ι) (S : Finset ι) : BlockAssign V ι :=
  fun t => if t ∈ S then ρ t else none

@[simp] theorem BlockAssign.restrict_apply (ρ : BlockAssign V ι) (S : Finset ι) (t : ι) :
    ρ.restrict S t = if t ∈ S then ρ t else none := rfl

/-- Turn a partial block assignment into a total assignment using a default `false` outside
its domain. -/
@[expose] def BlockAssign.toAssign (part : V → ι) (ρ : BlockAssign V ι) : V → Bool :=
  fun v => match ρ (part v) with | some f => f v | none => false

omit [DecidableEq ι] in
@[simp] theorem BlockAssign.toAssign_apply (part : V → ι) (ρ : BlockAssign V ι) (v : V) :
    ρ.toAssign part v = match ρ (part v) with | some f => f v | none => false := rfl

/-- A clause `c` is covered by `ρ` if every block touched by `c` is in the domain of `ρ`. -/
@[expose] def BlockAssign.CoversClause (part : V → ι) (ρ : BlockAssign V ι) (c : Clause V) : Prop :=
  ∀ l ∈ c, (ρ (part l.1)).isSome

/-- Agreement of two partial block assignments on every block touched by `c` implies equal
clause evaluation. -/
private theorem eval_clause_eq_of_blockAssign_agree {V ι : Type*} {part : V → ι}
    {ρ₁ ρ₂ : BlockAssign V ι} {c : Clause V}
    (h : ∀ l ∈ c, ρ₁ (part l.1) = ρ₂ (part l.1)) :
    c.eval (ρ₁.toAssign part) = c.eval (ρ₂.toAssign part) := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    have hl : ρ₁.toAssign part l.1 = ρ₂.toAssign part l.1 := by
      simp only [BlockAssign.toAssign, h l List.mem_cons_self]
    simp only [Clause.eval_cons, Literal.eval, hl,
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]

/-- **Block-Width Duplicator Game Lemma**: If there exists a nonempty family `ℋ` of partial
block assignments closed under restriction, extendable by one block whenever its domain has
size at most `b`, and satisfying every axiom clause whose blocks it covers, then `φ` has no
resolution refutation of block-width at most `b`. -/
theorem not_refutableInBlockWidth_of_duplicatorFamily [DecidableEq V] [Fintype ι]
    (part : V → ι) (φ : CNF V) (b : ℕ)
    (ℋ : Set (BlockAssign V ι))
    (hne : ℋ.Nonempty)
    (hres : ∀ ρ ∈ ℋ, ∀ S : Finset ι, ρ.restrict S ∈ ℋ)
    (hext : ∀ ρ ∈ ℋ, ρ.dom.card ≤ b → ∀ t : ι,
      ∃ ρ' ∈ ℋ, (∀ s, (ρ s).isSome → ρ' s = ρ s) ∧ (ρ' t).isSome)
    (hax : ∀ c ∈ φ, ∀ ρ ∈ ℋ, ρ.CoversClause part c → c.eval (ρ.toAssign part) = true) :
    ¬ RefutableInBlockWidth part φ b := by
  rintro ⟨ls, hp, hnil, hbw⟩
  have hsound : (∀ c ∈ ls, clauseBlockWidth part c ≤ b) →
      ∀ c ∈ ls, ∀ ρ ∈ ℋ, ρ.CoversClause part c → c.eval (ρ.toAssign part) = true := by
    clear hnil hbw
    induction hp with
    | nil => intro _ c hc; exact (List.not_mem_nil hc).elim
    | @mem ls c _ hc ih =>
      intro hbw' d hd ρ hρ hcov
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact hax d hc ρ hρ hcov
      · exact ih (fun e he => hbw' e (List.mem_cons_of_mem _ he)) d hd' ρ hρ hcov
    | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
      intro hbw' d hd ρ hρ hcov
      rcases List.mem_cons.1 hd with rfl | hd'
      · set r := c₁.resolvent c₂ v
        set S : Finset ι := (r.map fun l => part l.1).toFinset
        have hScard : S.card ≤ b := hbw' r List.mem_cons_self
        let ρ₀ := ρ.restrict S
        have hρ₀ : ρ₀ ∈ ℋ := hres ρ hρ S
        have hdom₀ : ρ₀.dom.card ≤ b := by
          refine (Finset.card_le_card (t := S) fun t ht => ?_).trans hScard
          simp only [BlockAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and,
            ρ₀, BlockAssign.restrict] at ht
          by_contra hnt
          simp [hnt] at ht
        obtain ⟨ρ', hρ', hag, hvt⟩ := hext ρ₀ hρ₀ hdom₀ (part v)
        have hagree_r : ∀ l ∈ r, ρ' (part l.1) = ρ (part l.1) := by
          intro l hl
          have hmemS : part l.1 ∈ S := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
          have hsome : (ρ₀ (part l.1)).isSome := by
            simp only [ρ₀, BlockAssign.restrict, hmemS, ↓reduceIte]
            exact hcov l hl
          rw [hag (part l.1) hsome]
          simp [ρ₀, hmemS]
        have hcov_r' : ρ'.CoversClause part r := by
          intro l hl; rw [hagree_r l hl]; exact hcov l hl
        have hcov1 : ρ'.CoversClause part c₁ := by
          intro l hl
          by_cases hlv : l = (v, true)
          · subst hlv; exact hvt
          · exact hcov_r' l (List.mem_append_left _ (List.mem_filter.2 ⟨hl, by simp [hlv]⟩))
        have hcov2 : ρ'.CoversClause part c₂ := by
          intro l hl
          by_cases hlv : l = (v, false)
          · subst hlv; exact hvt
          · exact hcov_r' l (List.mem_append_right _ (List.mem_filter.2 ⟨hl, by simp [hlv]⟩))
        have hbw_tail : ∀ c ∈ ls, clauseBlockWidth part c ≤ b :=
          fun e he => hbw' e (List.mem_cons_of_mem _ he)
        have hev1 := ih hbw_tail c₁ h₁ ρ' hρ' hcov1
        have hev2 := ih hbw_tail c₂ h₂ ρ' hρ' hcov2
        have hevr := Clause.eval_resolvent v hev1 hev2
        rw [← eval_clause_eq_of_blockAssign_agree hagree_r]
        exact hevr
      · exact ih (fun e he => hbw' e (List.mem_cons_of_mem _ he)) d hd' ρ hρ hcov
  obtain ⟨ρ, hρ⟩ := hne
  have := hsound hbw [] hnil ρ hρ (fun _ h => (List.not_mem_nil h).elim)
  simp [Clause.eval] at this

end DuplicatorGame

/-! ### Part 2: Resolution Building Blocks (Binary Bit-Tree & Sequential Elimination) -/

section ResHelpers

/-- `bitsNe base k val` is the clause falsified iff the `k` variables `base .. base + k - 1`
encode `val` in little-endian binary. -/
@[expose] def bitsNe (base k val : ℕ) : Clause ℕ :=
  (List.range k).map fun j => (base + j, !Nat.testBit val j)

theorem length_bitsNe (base k val : ℕ) : (bitsNe base k val).length = k := by
  simp [bitsNe]

theorem mem_bitsNe_iff {base k val : ℕ} {l : Literal ℕ} :
    l ∈ bitsNe base k val ↔ ∃ j < k, l = (base + j, !Nat.testBit val j) := by
  simp only [bitsNe, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem eval_bitsNe_eq_false_iff (x : ℕ → Bool) (base k val : ℕ) :
    (bitsNe base k val).eval x = false ↔ ∀ j < k, x (base + j) = Nat.testBit val j := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  constructor
  · intro h j hj
    have := h (base + j, !Nat.testBit val j) (mem_bitsNe_iff.2 ⟨j, hj, rfl⟩)
    cases htb : Nat.testBit val j <;> cases hx : x (base + j) <;> simp_all
  · intro h l hl
    obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
    have := h j hj
    cases htb : Nat.testBit val j <;> cases hx : x (base + j) <;> simp_all

theorem eval_bitsNe_of_bits_eq {x : ℕ → Bool} {base k u val : ℕ}
    (hu : u < 2 ^ k) (hval : val < 2 ^ k) (hne : u ≠ val)
    (hx : ∀ j < k, x (base + j) = Nat.testBit u j) :
    (bitsNe base k val).eval x = true := by
  by_contra h
  have hfalse : (bitsNe base k val).eval x = false := by
    cases he : (bitsNe base k val).eval x <;> simp_all
  rw [eval_bitsNe_eq_false_iff] at hfalse
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · rw [← hx j hj, hfalse j hj]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Append a valid resolution step (`resolvent`) keeping proof validity. -/
private theorem isProof_resolvent_cons {φ : CNF ℕ} {ls : List (Clause ℕ)}
    (hp : φ.IsProof ls) {c₁ c₂ : Clause ℕ} (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) {v : ℕ}
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    φ.IsProof (c₁.resolvent c₂ v :: ls) :=
  CNF.IsProof.resolvent v hp h₁ h₂ hv₁ hv₂

/-- Helper: literals in `c₁.resolvent c₂ v` come from `c₁ \ {(v, true)}` or `c₂ \ {(v, false)}`. -/
private theorem mem_resolvent_elim {c₁ c₂ : Clause ℕ} {v : ℕ} {l : Literal ℕ}
    (hl : l ∈ c₁.resolvent c₂ v) :
    (l ∈ c₁ ∧ l ≠ (v, true)) ∨ (l ∈ c₂ ∧ l ≠ (v, false)) := by
  simp only [Clause.resolvent, List.mem_append, List.mem_filter, decide_eq_true_eq, ne_eq] at hl
  exact hl

/-- **Binary Bit-Tree Resolution**: Given a valid proof `ls` and a target clause `T`, if for every
`val < 2 ^ k` there is a clause `C ∈ ls` with `C ⊆ bitsNe base k val ++ T`, then we can extend `ls`
by at most `2 ^ k` resolution steps to derive a clause `C₀ ⊆ T`, with every newly added clause
being a subclause of `bitsNe base k' val' ++ T` (hence having block-width bounded by the blocks of
`{base .. base + k - 1}` and `T`). -/
theorem resolve_bits_tree {φ : CNF ℕ} (part : ℕ → ℕ) (base : ℕ) (T : Clause ℕ) (B : ℕ)
    (hB : ∀ (k' val' : ℕ) (c : Clause ℕ),
      (∀ l ∈ c, l ∈ bitsNe base k' val' ∨ l ∈ T) → k' ≤ B →
      clauseBlockWidth part c ≤ 2) :
    ∀ (k : ℕ) (_ : k ≤ B) (ls : List (Clause ℕ)),
      φ.IsProof ls →
      (∀ val < 2 ^ k, ∃ c ∈ ls, ∀ l ∈ c, l ∈ bitsNe base k val ∨ l ∈ T) →
      ∃ (ls' : List (Clause ℕ)) (c₀ : Clause ℕ),
        φ.IsProof ls' ∧
        (∀ c ∈ ls, c ∈ ls') ∧
        ls'.length ≤ ls.length + 2 ^ k ∧
        (∀ c ∈ ls', c ∈ ls ∨ clauseBlockWidth part c ≤ 2) ∧
        c₀ ∈ ls' ∧
        (∀ l ∈ c₀, l ∈ T) := by
  intro k
  induction k with
  | zero =>
    intro _ ls hp hleaves
    obtain ⟨c₀, hc₀m, hc₀sub⟩ := hleaves 0 (by norm_num)
    refine ⟨ls, c₀, hp, fun _ h => h, Nat.le_add_right _ _, fun _ h => Or.inl h, hc₀m, ?_⟩
    intro l hl
    rcases hc₀sub l hl with hbit | hT
    · simp [bitsNe] at hbit
    · exact hT
  | succ k ih =>
    intro hkB ls hp hleaves
    -- First resolve on bit `k` (highest bit): for each `u < 2 ^ k`, combine `u` (bit `k` = 0,
    -- literal `(base + k, true)`) and `u + 2 ^ k` (bit `k` = 1, literal `(base + k, false)`).
    suffices hstep : ∀ (t : ℕ) (_ : t ≤ 2 ^ k),
        ∃ ls₁ : List (Clause ℕ),
          φ.IsProof ls₁ ∧
          (∀ c ∈ ls, c ∈ ls₁) ∧
          ls₁.length ≤ ls.length + t ∧
          (∀ c ∈ ls₁, c ∈ ls ∨ clauseBlockWidth part c ≤ 2) ∧
          (∀ u < t, ∃ c ∈ ls₁, ∀ l ∈ c, l ∈ bitsNe base k u ∨ l ∈ T) by
      obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hbw₁, hleaves₁⟩ := hstep (2 ^ k) le_rfl
      obtain ⟨ls₂, c₀, hp₂, hsub₂, hlen₂, hbw₂, hc₀m, hc₀T⟩ :=
        ih (Nat.le_of_succ_le hkB) ls₁ hp₁ hleaves₁
      refine ⟨ls₂, c₀, hp₂, fun c hc => hsub₂ c (hsub₁ c hc), ?_, ?_, hc₀m, hc₀T⟩
      · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        omega
      · intro c hc
        rcases hbw₂ c hc with hc₁ | hbwc
        · exact hbw₁ c hc₁
        · exact Or.inr hbwc
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨ls, hp, fun _ h => h, le_rfl, fun _ h => Or.inl h, fun _ h => by omega⟩
    | succ t iht =>
      intro ht
      obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hbw₁, hdone⟩ := iht (Nat.le_of_lt ht)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
      obtain ⟨c₀, hc₀m, hc₀sub⟩ := hleaves t (by omega)
      obtain ⟨c₁, hc₁m, hc₁sub⟩ := hleaves (t + 2 ^ k) (by omega)
      have htb_t_lt : ∀ j < k, Nat.testBit (t + 2 ^ k) j = Nat.testBit t j := by
        intro j hj
        have hsplit : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
        have heven : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
          rw [← pow_succ']; congr 1; omega
        simp only [Nat.testBit_eq_decide_div_mod_eq, hsplit,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), heven, Nat.add_mul_mod_self_left]
      have htb_t_k0 : Nat.testBit t k = false := Nat.testBit_lt_two_pow (by omega)
      have htb_t_k1 : Nat.testBit (t + 2 ^ k) k = true := by
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, htb_t_k0]; rfl
      have hsub_of_ne0 : ∀ l ∈ c₀, l ≠ (base + k, true) → l ∈ bitsNe base k t ∨ l ∈ T := by
        intro l hl hne
        rcases hc₀sub l hl with hb | hT
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
          by_cases hjk : j = k
          · subst hjk; simp [htb_t_k0] at hne
          · exact Or.inl (mem_bitsNe_iff.2 ⟨j, by omega, rfl⟩)
        · exact Or.inr hT
      have hsub_of_ne1 : ∀ l ∈ c₁, l ≠ (base + k, false) → l ∈ bitsNe base k t ∨ l ∈ T := by
        intro l hl hne
        rcases hc₁sub l hl with hb | hT
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
          by_cases hjk : j = k
          · subst hjk; simp [htb_t_k1] at hne
          · left; exact mem_bitsNe_iff.2 ⟨j, by omega, by rw [htb_t_lt j (by omega)]⟩
        · exact Or.inr hT
      by_cases h0 : (base + k, true) ∈ c₀
      · by_cases h1 : (base + k, false) ∈ c₁
        · set r := c₀.resolvent c₁ (base + k)
          have hr_sub : ∀ l ∈ r, l ∈ bitsNe base k t ∨ l ∈ T := by
            intro l hl
            rcases mem_resolvent_elim hl with ⟨hl0, hne0⟩ | ⟨hl1, hne1⟩
            · exact hsub_of_ne0 l hl0 hne0
            · exact hsub_of_ne1 l hl1 hne1
          refine ⟨r :: ls₁,
            isProof_resolvent_cons hp₁ (hsub₁ c₀ hc₀m) (hsub₁ c₁ hc₁m) h0 h1,
            fun c hc => List.mem_cons_of_mem _ (hsub₁ c hc),
            by simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hc'
            · exact Or.inr (hB k t r hr_sub (Nat.le_of_succ_le hkB))
            · exact hbw₁ c hc'
          · intro u hu
            rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hlt | rfl
            · obtain ⟨c, hcm, hcsub⟩ := hdone u hlt
              exact ⟨c, List.mem_cons_of_mem _ hcm, hcsub⟩
            · exact ⟨r, List.mem_cons_self, hr_sub⟩
        · refine ⟨ls₁, hp₁, hsub₁, by omega, hbw₁, fun u hu => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hlt | rfl
          · exact hdone u hlt
          · exact ⟨c₁, hsub₁ c₁ hc₁m, fun l hl =>
              hsub_of_ne1 l hl fun heq => h1 (heq ▸ hl)⟩
      · refine ⟨ls₁, hp₁, hsub₁, by omega, hbw₁, fun u hu => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hlt | rfl
        · exact hdone u hlt
        · exact ⟨c₀, hsub₁ c₀ hc₀m, fun l hl =>
            hsub_of_ne0 l hl fun heq => h0 (heq ▸ hl)⟩

private theorem clauseBlockWidth_le_two_of_subset' {part : ℕ → ℕ} {t₁ t₂ : ℕ} {c : Clause ℕ}
    (h : ∀ l ∈ c, part l.1 = t₁ ∨ part l.1 = t₂) :
    clauseBlockWidth part c ≤ 2 := by
  have hsub : (c.map fun l => part l.1).toFinset ⊆ ({t₁, t₂} : Finset ℕ) := by
    intro q hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    rcases h l hl with h1 | h2
    · simp [h1]
    · simp [h2]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Sequential Positive-Literal Elimination**: Given a clause `C ∈ ls` whose literals all belong
to `{(v, true) | v ∈ S} ∪ T` (with variables in `S` in block `t₁` and literals in `T` in block
`t₂`), and for every `v ∈ S` a clause `imp_v ∈ ls` with `imp_v ⊆ (v, false) :: T`, resolve away all
literals of `S` from `C` in at most `S.length` steps, producing `C' ⊆ T` with every newly added
clause having block-width `≤ 2`. -/
private theorem resolve_elim_pos {φ : CNF ℕ} (part : ℕ → ℕ) (t₁ t₂ : ℕ) (T : Clause ℕ)
    (hT_part : ∀ l ∈ T, part l.1 = t₂) :
    ∀ (S : List ℕ) (_ : ∀ u ∈ S, part u = t₁) (ls : List (Clause ℕ)) (c : Clause ℕ),
      φ.IsProof ls →
      c ∈ ls →
      (∀ l ∈ c, (∃ v ∈ S, l = (v, true)) ∨ l ∈ T) →
      (∀ v ∈ S, ∃ d ∈ ls, ∀ l ∈ d, l = (v, false) ∨ l ∈ T) →
      ∃ (ls' : List (Clause ℕ)) (c' : Clause ℕ),
        φ.IsProof ls' ∧
        (∀ d ∈ ls, d ∈ ls') ∧
        ls'.length ≤ ls.length + S.length ∧
        (∀ d ∈ ls', d ∈ ls ∨ clauseBlockWidth part d ≤ 2) ∧
        c' ∈ ls' ∧
        (∀ l ∈ c', l ∈ T) := by
  intro S
  induction S with
  | nil =>
    intro _ ls c hp hcm hcsub _
    refine ⟨ls, c, hp, fun _ h => h, le_rfl, fun _ h => Or.inl h, hcm, ?_⟩
    intro l hl
    rcases hcsub l hl with ⟨v, hv, _⟩ | hT
    · exact (List.not_mem_nil hv).elim
    · exact hT
  | cons v rest ih =>
    intro hS ls c hp hcm hcsub himp
    have hrest_part : ∀ u ∈ rest, part u = t₁ := fun u hu => hS u (List.mem_cons_of_mem _ hu)
    by_cases hv : (v, true) ∈ c
    · obtain ⟨d, hdm, hdsub⟩ := himp v List.mem_cons_self
      by_cases hdv : (v, false) ∈ d
      · set r := c.resolvent d v
        have hrsub : ∀ l ∈ r, (∃ u ∈ rest, l = (u, true)) ∨ l ∈ T := by
          intro l hl
          rcases mem_resolvent_elim hl with ⟨hlc, hne⟩ | ⟨hld, hne⟩
          · rcases hcsub l hlc with ⟨u, hu, rfl⟩ | hT
            · rcases List.mem_cons.1 hu with rfl | hurest
              · exact (hne rfl).elim
              · exact Or.inl ⟨u, hurest, rfl⟩
            · exact Or.inr hT
          · rcases hdsub l hld with rfl | hT
            · exact (hne rfl).elim
            · exact Or.inr hT
        have hr_bw : clauseBlockWidth part r ≤ 2 :=
          clauseBlockWidth_le_two_of_subset' fun l hl => by
            rcases hrsub l hl with ⟨u, hu, rfl⟩ | hT
            · exact Or.inl (hrest_part u hu)
            · exact Or.inr (hT_part l hT)
        obtain ⟨ls', c', hp', hsub', hlen', hbw', hc'm, hc'T⟩ :=
          ih hrest_part (r :: ls) r (isProof_resolvent_cons hp hcm hdm hv hdv)
            List.mem_cons_self hrsub
            (fun u hu => by
              obtain ⟨du, hdum, hdusub⟩ := himp u (List.mem_cons_of_mem _ hu)
              exact ⟨du, List.mem_cons_of_mem _ hdum, hdusub⟩)
        refine ⟨ls', c', hp', fun e he => hsub' e (List.mem_cons_of_mem _ he),
          by simp only [List.length_cons] at hlen' ⊢; omega, ?_, hc'm, hc'T⟩
        intro e he
        rcases hbw' e he with he1 | hbwe
        · rcases List.mem_cons.1 he1 with rfl | he0
          · exact Or.inr hr_bw
          · exact Or.inl he0
        · exact Or.inr hbwe
      · refine ⟨ls, d, hp, fun _ h => h, Nat.le_add_right _ _, fun _ h => Or.inl h, hdm, ?_⟩
        intro l hl
        rcases hdsub l hl with rfl | hT
        · exact (hdv hl).elim
        · exact hT
    · have hcsub' : ∀ l ∈ c, (∃ u ∈ rest, l = (u, true)) ∨ l ∈ T := by
        intro l hl
        rcases hcsub l hl with ⟨u, hu, rfl⟩ | hT
        · rcases List.mem_cons.1 hu with rfl | hurest
          · exact (hv hl).elim
          · exact Or.inl ⟨u, hurest, rfl⟩
        · exact Or.inr hT
      obtain ⟨ls', c', hp', hsub', hlen', hbw', hc'm, hc'T⟩ :=
        ih hrest_part ls c hp hcm hcsub' (fun u hu => himp u (List.mem_cons_of_mem _ hu))
      exact ⟨ls', c', hp', hsub', by simp only [List.length_cons]; omega, hbw', hc'm, hc'T⟩

end ResHelpers

/-! ### Part 3: The Layered Refutation-Search Formula `amFormula` -/

section AMFormula

/-- Level width parameter `L = 3 b + 2` for the layered block-width formula of Section 3. -/
@[expose] def amWidthL (b : ℕ) : ℕ := 3 * b + 2
/-- Total number of blocks `n * L + 1` in the layered formula (root and `n` levels of width `L`). -/
@[expose] def amNumBlocks (n b : ℕ) : ℕ := n * amWidthL b + 1
/-- Bit-width `⌈log₂ L⌉` for encoding a child slot pointer in `0 .. L - 1`. -/
@[expose] def amBitsL (b : ℕ) : ℕ := Nat.clog 2 (amWidthL b)
/-- Bit-width `max ⌈log₂ m⌉ 1` for encoding a clause index pointer in `0 .. m - 1`. -/
@[expose] def amBitsQ (m : ℕ) : ℕ := max (Nat.clog 2 m) 1
/-- Uniform number of variables `2 n + 2 amBitsL b + amBitsQ m` inside each block. -/
@[expose] def amBlockSize (n m b : ℕ) : ℕ := 2 * n + 2 * amBitsL b + amBitsQ m

theorem amWidthL_eq (b : ℕ) : amWidthL b = 3 * b + 2 := rfl
theorem amNumBlocks_eq (n b : ℕ) : amNumBlocks n b = n * amWidthL b + 1 := rfl
theorem amBitsL_eq (b : ℕ) : amBitsL b = Nat.clog 2 (amWidthL b) := rfl
theorem amBitsQ_eq (m : ℕ) : amBitsQ m = max (Nat.clog 2 m) 1 := rfl
theorem amBlockSize_eq (n m b : ℕ) :
    amBlockSize n m b = 2 * n + 2 * amBitsL b + amBitsQ m := rfl

/-- Child block index at level `d + 1` (`0 ≤ d < n`) with slot `a < L`. -/
@[expose] def childBlock (L d a : ℕ) : ℕ := 1 + d * L + a

theorem childBlock_eq (L d a : ℕ) : childBlock L d a = 1 + d * L + a := rfl

/-- Level of block `t` (`0` for root, `1 .. n` for non-root blocks). -/
@[expose] def blockLevel (L t : ℕ) : ℕ := if t = 0 then 0 else (t - 1) / L + 1

theorem blockLevel_eq (L t : ℕ) : blockLevel L t = if t = 0 then 0 else (t - 1) / L + 1 := rfl

theorem blockLevel_zero (L : ℕ) : blockLevel L 0 = 0 := rfl

theorem blockLevel_childBlock {L d a : ℕ} (ha : a < L) :
    blockLevel L (childBlock L d a) = d + 1 := by
  unfold blockLevel childBlock
  have hne : 1 + d * L + a ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hsub : 1 + d * L + a - 1 = a + L * d := by ring_nf; omega
  have hLpos : 0 < L := by omega
  rw [hsub, Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem childBlock_lt_numBlocks {n b d a : ℕ} (hd : d < n) (ha : a < amWidthL b) :
    childBlock (amWidthL b) d a < amNumBlocks n b := by
  unfold childBlock amNumBlocks
  have h1 : d + 1 ≤ n := hd
  have h2 : (d + 1) * amWidthL b ≤ n * amWidthL b := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  omega

/-- Variable index for the dual-rail bit encoding variable `v` with polarity `pol` in block `t`. -/
@[expose] def varD (n m b t v : ℕ) (pol : Bool) : ℕ :=
  t * amBlockSize n m b + 2 * v + (if pol then 1 else 0)

/-- Variable index for bit `j` of the first child-slot pointer `p₁` in block `t`. -/
@[expose] def varP1 (n m b t j : ℕ) : ℕ :=
  t * amBlockSize n m b + 2 * n + j

/-- Variable index for bit `j` of the second child-slot pointer `p₂` in block `t`. -/
@[expose] def varP2 (n m b t j : ℕ) : ℕ :=
  t * amBlockSize n m b + 2 * n + amBitsL b + j

/-- Variable index for bit `j` of the clause-index pointer `q` in block `t`. -/
@[expose] def varQ (n m b t j : ℕ) : ℕ :=
  t * amBlockSize n m b + 2 * n + 2 * amBitsL b + j

theorem varD_eq (n m b t v : ℕ) (pol : Bool) :
    varD n m b t v pol = t * amBlockSize n m b + 2 * v + (if pol then 1 else 0) := rfl
theorem varP1_eq (n m b t j : ℕ) : varP1 n m b t j = t * amBlockSize n m b + 2 * n + j := rfl
theorem varP2_eq (n m b t j : ℕ) :
    varP2 n m b t j = t * amBlockSize n m b + 2 * n + amBitsL b + j := rfl
theorem varQ_eq (n m b t j : ℕ) :
    varQ n m b t j = t * amBlockSize n m b + 2 * n + 2 * amBitsL b + j := rfl

private theorem div_blockSize_add {ℓ t off : ℕ} (hoff : off < ℓ) :
    (t * ℓ + off) / ℓ = t := by
  have hpos : 0 < ℓ := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, Nat.add_zero]

theorem varD_div_blockSize {n m b t v : ℕ} (hv : v < n) (pol : Bool) :
    varD n m b t v pol / amBlockSize n m b = t := by
  unfold varD
  rw [Nat.add_assoc]
  apply div_blockSize_add
  unfold amBlockSize amBitsQ
  cases pol <;> simp <;> omega

theorem varP1_div_blockSize {n m b t j : ℕ} (hj : j < amBitsL b) :
    varP1 n m b t j / amBlockSize n m b = t := by
  unfold varP1
  rw [Nat.add_assoc]
  apply div_blockSize_add
  unfold amBlockSize amBitsQ
  omega

theorem varP2_div_blockSize {n m b t j : ℕ} (hj : j < amBitsL b) :
    varP2 n m b t j / amBlockSize n m b = t := by
  unfold varP2
  have h : t * amBlockSize n m b + 2 * n + amBitsL b + j =
      t * amBlockSize n m b + (2 * n + amBitsL b + j) := by omega
  rw [h]
  apply div_blockSize_add
  unfold amBlockSize amBitsQ
  omega

theorem varQ_div_blockSize {n m b t j : ℕ} (hj : j < amBitsQ m) :
    varQ n m b t j / amBlockSize n m b = t := by
  unfold varQ
  have h : t * amBlockSize n m b + 2 * n + 2 * amBitsL b + j =
      t * amBlockSize n m b + (2 * n + 2 * amBitsL b + j) := by omega
  rw [h]
  apply div_blockSize_add
  unfold amBlockSize
  omega

/-- Root unit clauses `¬D(0, v, pol)`. -/
@[expose] def amRootClauses (n m b : ℕ) : CNF ℕ :=
  (List.range n).flatMap fun v =>
    [[(varD n m b 0 v false, false)], [(varD n m b 0 v true, false)]]

theorem amRootClauses_eq (n m b : ℕ) :
    amRootClauses n m b =
      (List.range n).flatMap fun v =>
        [[(varD n m b 0 v false, false)], [(varD n m b 0 v true, false)]] := rfl

/-- Leaf clauses at level `n` (blocks `childBlock L (n - 1) a` for `a < L`). -/
@[expose] def amLeafClauses (φ : CNF ℕ) (n b : ℕ) : CNF ℕ :=
  let m := φ.length
  let L := amWidthL b
  let kq := amBitsQ m
  let powQ := 2 ^ kq
  (List.range L).flatMap fun a =>
    let t := childBlock L (n - 1) a
    let baseQ := varQ n m b t 0
    let oob := ((List.range powQ).filter fun q => decide (m ≤ q)).map fun q =>
      bitsNe baseQ kq q
    let valid := (φ.zipIdx).flatMap fun ⟨cl, q⟩ =>
      cl.map fun lit => bitsNe baseQ kq q ++ [(varD n m b t lit.1 lit.2, true)]
    oob ++ valid

theorem amLeafClauses_eq (φ : CNF ℕ) (n b : ℕ) :
    amLeafClauses φ n b =
      (List.range (amWidthL b)).flatMap fun a =>
        let m := φ.length
        let t := childBlock (amWidthL b) (n - 1) a
        let baseQ := varQ n m b t 0
        (((List.range (2 ^ amBitsQ m)).filter fun q => decide (m ≤ q)).map fun q =>
          bitsNe baseQ (amBitsQ m) q) ++
        (φ.zipIdx).flatMap fun ⟨cl, q⟩ =>
          cl.map fun lit => bitsNe baseQ (amBitsQ m) q ++ [(varD n m b t lit.1 lit.2, true)] := rfl

/-- Blocks at level `d` (`0 ≤ d < n`). -/
@[expose] def levelBlocks (L d : ℕ) : List ℕ :=
  match d with
  | 0 => [0]
  | d' + 1 => (List.range L).map fun a => childBlock L d' a

@[simp] theorem levelBlocks_zero (L : ℕ) : levelBlocks L 0 = [0] := rfl
@[simp] theorem levelBlocks_succ (L d' : ℕ) :
    levelBlocks L (d' + 1) = (List.range L).map fun a => childBlock L d' a := rfl

/-- Internal resolution-step clauses at levels `0 ≤ d < n`. -/
@[expose] def amInternalClauses (n m b : ℕ) : CNF ℕ :=
  let L := amWidthL b
  let kL := amBitsL b
  let powL := 2 ^ kL
  (List.range n).flatMap fun d =>
    (levelBlocks L d).flatMap fun t =>
      let base1 := varP1 n m b t 0
      let base2 := varP2 n m b t 0
      let oob1 := ((List.range powL).filter fun a => decide (L ≤ a)).map fun a =>
        bitsNe base1 kL a
      let oob2 := ((List.range powL).filter fun a => decide (L ≤ a)).map fun a =>
        bitsNe base2 kL a
      let step1 := (List.range L).flatMap fun a =>
        let ch := childBlock L d a
        (List.range n).flatMap fun v =>
          [false, true].flatMap fun pol =>
            if v = d ∧ pol = true then []
            else [bitsNe base1 kL a ++
              [(varD n m b ch v pol, false), (varD n m b t v pol, true)]]
      let step2 := (List.range L).flatMap fun a =>
        let ch := childBlock L d a
        (List.range n).flatMap fun v =>
          [false, true].flatMap fun pol =>
            if v = d ∧ pol = false then []
            else [bitsNe base2 kL a ++
              [(varD n m b ch v pol, false), (varD n m b t v pol, true)]]
      oob1 ++ oob2 ++ step1 ++ step2

theorem amInternalClauses_eq (n m b : ℕ) :
    amInternalClauses n m b =
      let L := amWidthL b
      let kL := amBitsL b
      let powL := 2 ^ kL
      (List.range n).flatMap fun d =>
        (levelBlocks L d).flatMap fun t =>
          let base1 := varP1 n m b t 0
          let base2 := varP2 n m b t 0
          (((List.range powL).filter fun a => decide (L ≤ a)).map fun a =>
            bitsNe base1 kL a) ++
          (((List.range powL).filter fun a => decide (L ≤ a)).map fun a =>
            bitsNe base2 kL a) ++
          ((List.range L).flatMap fun a =>
            let ch := childBlock L d a
            (List.range n).flatMap fun v =>
              [false, true].flatMap fun pol =>
                if v = d ∧ pol = true then []
                else [bitsNe base1 kL a ++
                  [(varD n m b ch v pol, false), (varD n m b t v pol, true)]]) ++
          ((List.range L).flatMap fun a =>
            let ch := childBlock L d a
            (List.range n).flatMap fun v =>
              [false, true].flatMap fun pol =>
                if v = d ∧ pol = false then []
                else [bitsNe base2 kL a ++
                  [(varD n m b ch v pol, false), (varD n m b t v pol, true)]]) := rfl

/-- The complete layered block-width formula `amFormula φ n b`. -/
@[expose] def amFormula (φ : CNF ℕ) (n b : ℕ) : CNF ℕ :=
  amRootClauses n φ.length b ++ amLeafClauses φ n b ++ amInternalClauses n φ.length b

theorem amFormula_eq (φ : CNF ℕ) (n b : ℕ) :
    amFormula φ n b =
      amRootClauses n φ.length b ++ amLeafClauses φ n b ++ amInternalClauses n φ.length b := rfl

private theorem clauseBlockWidth_le_two_of_subset {part : ℕ → ℕ} {t₁ t₂ : ℕ} {c : Clause ℕ}
    (h : ∀ l ∈ c, part l.1 = t₁ ∨ part l.1 = t₂) :
    clauseBlockWidth part c ≤ 2 :=
  clauseBlockWidth_le_two_of_subset' h

private theorem clauseBlockWidth_le_one_of_eq {part : ℕ → ℕ} {t : ℕ} {c : Clause ℕ}
    (h : ∀ l ∈ c, part l.1 = t) :
    clauseBlockWidth part c ≤ 1 := by
  have hsub : (c.map fun l => part l.1).toFinset ⊆ ({t} : Finset ℕ) := by
    intro q hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    simp [h l hl]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Every variable in `amFormula φ n b` is `< amNumBlocks n b * amBlockSize n φ.length b`,
every clause has width `≤ max (amBitsL b) (amBitsQ φ.length) + 2`, and every clause has
block-width `≤ 2` under `fun v => v / amBlockSize n φ.length b`. -/
theorem amFormula_structural {φ : CNF ℕ} {n b : ℕ} (hn : 1 ≤ n)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    let m := φ.length
    let ℓ := amBlockSize n m b
    let K := amNumBlocks n b
    (∀ c ∈ amFormula φ n b, c.length ≤ max (amBitsL b) (amBitsQ m) + 2) ∧
    (∀ c ∈ amFormula φ n b, clauseBlockWidth (fun v => v / ℓ) c ≤ 2) ∧
    (∀ c ∈ amFormula φ n b, ∀ l ∈ c, l.1 < K * ℓ) := by
  intro m ℓ K
  have hmeq : φ.length = m := rfl
  have hℓpos : 0 < ℓ := by unfold ℓ amBlockSize amBitsQ; omega
  have hvarD_lt : ∀ t < K, ∀ v < n, ∀ pol, varD n m b t v pol < K * ℓ := by
    intro t ht v hv pol
    have h2 : (t + 1) * ℓ ≤ K * ℓ := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h2
    unfold varD
    have hℓeq : amBlockSize n m b = ℓ := rfl
    rw [hℓeq]
    unfold ℓ amBlockSize amBitsQ at h2 ⊢
    cases pol <;> simp <;> omega
  have hvarP1_lt : ∀ t < K, ∀ j < amBitsL b, varP1 n m b t j < K * ℓ := by
    intro t ht j hj
    have h2 : (t + 1) * ℓ ≤ K * ℓ := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h2
    unfold varP1
    have hℓeq : amBlockSize n m b = ℓ := rfl
    rw [hℓeq]
    unfold ℓ amBlockSize amBitsQ at h2 ⊢; omega
  have hvarP2_lt : ∀ t < K, ∀ j < amBitsL b, varP2 n m b t j < K * ℓ := by
    intro t ht j hj
    have h2 : (t + 1) * ℓ ≤ K * ℓ := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h2
    unfold varP2
    have hℓeq : amBlockSize n m b = ℓ := rfl
    rw [hℓeq]
    unfold ℓ amBlockSize amBitsQ at h2 ⊢; omega
  have hvarQ_lt : ∀ t < K, ∀ j < amBitsQ m, varQ n m b t j < K * ℓ := by
    intro t ht j hj
    have h2 : (t + 1) * ℓ ≤ K * ℓ := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h2
    unfold varQ
    have hℓeq : amBlockSize n m b = ℓ := rfl
    rw [hℓeq]
    unfold ℓ amBlockSize at h2 ⊢; omega
  have hlevel_lt : ∀ d < n, ∀ t ∈ levelBlocks (amWidthL b) d, t < K := by
    intro d hd t ht
    cases d with
    | zero =>
      simp only [levelBlocks, List.mem_singleton] at ht
      subst ht; change 0 < n * amWidthL b + 1; omega
    | succ d' =>
      simp only [levelBlocks, List.mem_map, List.mem_range] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact childBlock_lt_numBlocks (by omega) ha
  have hmem_all : ∀ c ∈ amFormula φ n b,
      c.length ≤ max (amBitsL b) (amBitsQ m) + 2 ∧
      clauseBlockWidth (fun v => v / ℓ) c ≤ 2 ∧
      ∀ l ∈ c, l.1 < K * ℓ := by
    intro c hc
    simp only [amFormula, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · -- Root clauses
      simp only [amRootClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      obtain ⟨v, hv, rfl | rfl⟩ := hc
      · refine ⟨by simp,
          clauseBlockWidth_le_two_of_subset (t₁ := 0) (t₂ := 0) fun l hl => ?_, fun l hl => ?_⟩
        · simp only [List.mem_singleton] at hl; subst hl
          exact Or.inl (varD_div_blockSize hv false)
        · simp only [List.mem_singleton] at hl; subst hl
          exact hvarD_lt 0 (show 0 < n * amWidthL b + 1 by omega) v hv false
      · refine ⟨by simp,
          clauseBlockWidth_le_two_of_subset (t₁ := 0) (t₂ := 0) fun l hl => ?_, fun l hl => ?_⟩
        · simp only [List.mem_singleton] at hl; subst hl
          exact Or.inl (varD_div_blockSize hv true)
        · simp only [List.mem_singleton] at hl; subst hl
          exact hvarD_lt 0 (show 0 < n * amWidthL b + 1 by omega) v hv true
    · -- Leaf clauses
      simp only [amLeafClauses, List.mem_flatMap, List.mem_range, List.mem_append,
        List.mem_map, List.mem_filter] at hc
      obtain ⟨a, ha, hleaf⟩ := hc
      set t := childBlock (amWidthL b) (n - 1) a
      have htK : t < K := childBlock_lt_numBlocks (by omega) ha
      rcases hleaf with ⟨q, _, rfl⟩ | ⟨⟨cl, q⟩, hclq, lit, hlit, rfl⟩
      · refine ⟨by simp [length_bitsNe, hmeq]; omega,
          clauseBlockWidth_le_two_of_subset (t₁ := t) (t₂ := t) fun l hl => ?_, fun l hl => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
          exact Or.inl (by
            simpa [varQ, Nat.add_assoc] using varQ_div_blockSize (n := n) (b := b) (t := t) hj)
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
          simpa [varQ, Nat.add_assoc] using hvarQ_lt t htK j hj
      · have hcl : cl ∈ φ := by
          rw [List.mem_zipIdx_iff_getElem?] at hclq
          exact List.mem_of_getElem? (by simpa using hclq)
        have hlv : lit.1 < n := hvars cl hcl lit hlit
        refine ⟨by simp [length_bitsNe, hmeq]; omega,
          clauseBlockWidth_le_two_of_subset (t₁ := t) (t₂ := t) fun l hl => ?_, fun l hl => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hl
          rcases hl with hb | rfl
          · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
            exact Or.inl (by simpa [varQ, Nat.add_assoc] using
              varQ_div_blockSize (n := n) (b := b) (t := t) hj)
          · exact Or.inl (varD_div_blockSize hlv lit.2)
        · simp only [List.mem_append, List.mem_singleton] at hl
          rcases hl with hb | rfl
          · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
            simpa [varQ, Nat.add_assoc] using hvarQ_lt t htK j hj
          · exact hvarD_lt t htK lit.1 hlv lit.2
    · -- Internal clauses
      simp only [amInternalClauses, List.mem_flatMap, List.mem_range, List.mem_append] at hc
      obtain ⟨d, hd, t, ht, hint⟩ := hc
      have htK : t < K := hlevel_lt d hd t ht
      rcases hint with ((hoob1 | hoob2) | hstep1) | hstep2
      · simp only [List.mem_map, List.mem_filter, List.mem_range] at hoob1
        obtain ⟨a, _, rfl⟩ := hoob1
        refine ⟨by simp [length_bitsNe]; omega,
          clauseBlockWidth_le_two_of_subset (t₁ := t) (t₂ := t) fun l hl => ?_, fun l hl => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
          exact Or.inl (by simpa [varP1, Nat.add_assoc] using
            varP1_div_blockSize (n := n) (m := m) (t := t) hj)
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
          simpa [varP1, Nat.add_assoc] using hvarP1_lt t htK j hj
      · simp only [List.mem_map, List.mem_filter, List.mem_range] at hoob2
        obtain ⟨a, _, rfl⟩ := hoob2
        refine ⟨by simp [length_bitsNe]; omega,
          clauseBlockWidth_le_two_of_subset (t₁ := t) (t₂ := t) fun l hl => ?_, fun l hl => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
          exact Or.inl (by simpa [varP2, Nat.add_assoc] using
            varP2_div_blockSize (n := n) (m := m) (t := t) hj)
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hl
          simpa [varP2, Nat.add_assoc] using hvarP2_lt t htK j hj
      · obtain ⟨a, ha, v, hv, pol, _, hcl⟩ := hstep1
        split_ifs at hcl with hcond
        · exact (List.not_mem_nil hcl).elim
        · simp only [List.mem_singleton] at hcl; subst hcl
          set ch := childBlock (amWidthL b) d a
          have hchK : ch < K := childBlock_lt_numBlocks hd ha
          refine ⟨by simp [length_bitsNe],
            clauseBlockWidth_le_two_of_subset (t₁ := t) (t₂ := ch) fun l hl => ?_,
            fun l hl => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with hb | rfl | rfl
            · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
              exact Or.inl (by simpa [varP1, Nat.add_assoc] using
                varP1_div_blockSize (n := n) (m := m) (t := t) hj)
            · exact Or.inr (varD_div_blockSize hv pol)
            · exact Or.inl (varD_div_blockSize hv pol)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with hb | rfl | rfl
            · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
              simpa [varP1, Nat.add_assoc] using hvarP1_lt t htK j hj
            · exact hvarD_lt ch hchK v hv pol
            · exact hvarD_lt t htK v hv pol
      · obtain ⟨a, ha, v, hv, pol, _, hcl⟩ := hstep2
        split_ifs at hcl with hcond
        · exact (List.not_mem_nil hcl).elim
        · simp only [List.mem_singleton] at hcl; subst hcl
          set ch := childBlock (amWidthL b) d a
          have hchK : ch < K := childBlock_lt_numBlocks hd ha
          refine ⟨by simp [length_bitsNe],
            clauseBlockWidth_le_two_of_subset (t₁ := t) (t₂ := ch) fun l hl => ?_,
            fun l hl => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with hb | rfl | rfl
            · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
              exact Or.inl (by simpa [varP2, Nat.add_assoc] using
                varP2_div_blockSize (n := n) (m := m) (t := t) hj)
            · exact Or.inr (varD_div_blockSize hv pol)
            · exact Or.inl (varD_div_blockSize hv pol)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with hb | rfl | rfl
            · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
              simpa [varP2, Nat.add_assoc] using hvarP2_lt t htK j hj
            · exact hvarD_lt ch hchK v hv pol
            · exact hvarD_lt t htK v hv pol
  exact ⟨fun c hc => (hmem_all c hc).1, fun c hc => (hmem_all c hc).2.1,
    fun c hc => (hmem_all c hc).2.2⟩

/-! ### Part 4: SAT Upper Bound (Small Block-Width-2 Resolution Refutation) -/

/-- Target clause `Sat_α(t) := ⋁_{v < n} D(t, v, α v)` for a satisfying assignment `α`. -/
private def satClause (n m b t : ℕ) (α : ℕ → Bool) : Clause ℕ :=
  (List.range n).map fun v => (varD n m b t v (α v), true)

private theorem mem_satClause_iff {n m b t : ℕ} {α : ℕ → Bool} {l : Literal ℕ} :
    l ∈ satClause n m b t α ↔ ∃ v < n, l = (varD n m b t v (α v), true) := by
  simp only [satClause, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

/-- Add a list of axiom clauses from `Φ` to a proof `ls`. -/
private theorem isProof_add_axioms {Φ : CNF ℕ} (part : ℕ → ℕ)
    (hax_bw : ∀ c ∈ Φ, clauseBlockWidth part c ≤ 2)
    (cs : List (Clause ℕ)) (hcs : ∀ c ∈ cs, c ∈ Φ)
    (ls : List (Clause ℕ)) (hp : Φ.IsProof ls) :
    ∃ ls' : List (Clause ℕ),
      Φ.IsProof ls' ∧
      (∀ c ∈ ls, c ∈ ls') ∧
      (∀ c ∈ cs, c ∈ ls') ∧
      ls'.length ≤ ls.length + cs.length ∧
      (∀ c ∈ ls', c ∈ ls ∨ clauseBlockWidth part c ≤ 2) := by
  induction cs generalizing ls with
  | nil =>
    exact ⟨ls, hp, fun _ h => h, fun _ h => (List.not_mem_nil h).elim, le_rfl, fun _ h => Or.inl h⟩
  | cons c rest ih =>
    have hc : c ∈ Φ := hcs c List.mem_cons_self
    obtain ⟨ls', hp', hsub', hrest', hlen', hbw'⟩ :=
      ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) (c :: ls) (CNF.IsProof.mem hp hc)
    refine ⟨ls', hp', fun d hd => hsub' d (List.mem_cons_of_mem _ hd), ?_,
      by simp only [List.length_cons] at hlen' ⊢; omega, ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact hsub' d List.mem_cons_self
      · exact hrest' d hd'
    · intro d hd
      rcases hbw' d hd with hd1 | hbwd
      · rcases List.mem_cons.1 hd1 with rfl | hd0
        · exact Or.inr (hax_bw d hc)
        · exact Or.inl hd0
      · exact Or.inr hbwd

private theorem two_pow_clog_le_two_mul {k : ℕ} (hk : 1 ≤ k) :
    2 ^ Nat.clog 2 k ≤ 2 * k := by
  have hle : Nat.clog 2 k ≤ Nat.log 2 k + 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).2 (le_of_lt (Nat.lt_pow_succ_log_self (by omega) k))
  calc 2 ^ Nat.clog 2 k
      ≤ 2 ^ (Nat.log 2 k + 1) := Nat.pow_le_pow_right (by omega) hle
    _ = 2 * 2 ^ Nat.log 2 k := by rw [pow_succ, mul_comm]
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- **SAT Upper Bound**: If `φ` is satisfiable (and nonempty with variables `< n`), then
`amFormula φ n b` has a resolution refutation of block-width at most `2` and size at most
`4 * L * m + (n * L + 1) * (2 * L * (n + 2) + 4 * L) + 2 * n + 1`. -/
theorem amFormula_refutable_of_satisfiable {φ : CNF ℕ} {n b : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ φ.length)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hsat : φ.Satisfiable) :
    let m := φ.length
    let L := amWidthL b
    let ℓ := amBlockSize n m b
    RefutableInSizeAndBlockWidth (fun v => v / ℓ) (amFormula φ n b)
      (4 * L * m + (n * L + 1) * (2 * L * (n + 2) + 4 * L) + 2 * n + 1) 2 := by
  intro m L ℓ
  set Φ := amFormula φ n b
  set part : ℕ → ℕ := fun v => v / ℓ
  obtain ⟨α, hα⟩ := hsat
  have hax_bw : ∀ c ∈ Φ, clauseBlockWidth part c ≤ 2 :=
    (amFormula_structural hn hvars).2.1
  have hpowQ_le : 2 ^ amBitsQ m ≤ 2 * m := by
    unfold amBitsQ
    by_cases h1 : Nat.clog 2 m ≤ 1
    · rw [max_eq_right h1]; omega
    · rw [max_eq_left (by omega)]
      exact two_pow_clog_le_two_mul hm
  have hLpos : 2 ≤ L := by unfold L amWidthL; omega
  have hpowL_le : 2 ^ amBitsL b ≤ 2 * L := two_pow_clog_le_two_mul (k := L) (by omega)
  -- Step 1: Derive a subclause of `Sat_α(t)` for every leaf block `t = childBlock L (n - 1) a`.
  have hleaf_step : ∀ (a : ℕ) (_ : a < L) (ls : List (Clause ℕ)),
      Φ.IsProof ls →
      (∀ c ∈ ls, clauseBlockWidth part c ≤ 2) →
      ∃ (ls' : List (Clause ℕ)) (c₀ : Clause ℕ),
        Φ.IsProof ls' ∧
        (∀ c ∈ ls, c ∈ ls') ∧
        ls'.length ≤ ls.length + 4 * m ∧
        (∀ c ∈ ls', clauseBlockWidth part c ≤ 2) ∧
        c₀ ∈ ls' ∧
        (∀ l ∈ c₀, l ∈ satClause n m b (childBlock L (n - 1) a) α) := by
    intro a ha ls hp hbw
    set t := childBlock L (n - 1) a
    set kq := amBitsQ m
    set baseQ := varQ n m b t 0
    -- For each `q < 2 ^ kq`, pick one axiom clause `ax_q ∈ Φ` with
    -- `ax_q ⊆ bitsNe baseQ kq q ++ Sat_α(t)`.
    have hex_ax : ∀ q < 2 ^ kq, ∃ c ∈ Φ,
        ∀ l ∈ c, l ∈ bitsNe baseQ kq q ∨ l ∈ satClause n m b t α := by
      intro q hq
      by_cases hqm : m ≤ q
      · refine ⟨bitsNe baseQ kq q, ?_, fun l hl => Or.inl hl⟩
        simp only [Φ, amFormula, List.mem_append, amLeafClauses, List.mem_flatMap, List.mem_range]
        left; right
        refine ⟨a, ha, Or.inl ?_⟩
        exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 hq, decide_eq_true hqm⟩, rfl⟩
      · have hqlt : q < φ.length := by omega
        have hcl_eval : (φ[q]'hqlt).eval α = true :=
          (CNF.eval_eq_true_iff α φ).1 hα (φ[q]'hqlt) (List.getElem_mem hqlt)
        obtain ⟨lit, hlitm, hlitev⟩ := (Clause.eval_eq_true_iff α _).1 hcl_eval
        have hlitv : lit.1 < n := hvars _ (List.getElem_mem hqlt) lit hlitm
        have hpol : lit.2 = α lit.1 := by simpa [beq_iff_eq] using hlitev.symm
        refine ⟨bitsNe baseQ kq q ++ [(varD n m b t lit.1 lit.2, true)], ?_, fun l hl => ?_⟩
        · simp only [Φ, amFormula, List.mem_append, amLeafClauses, List.mem_flatMap, List.mem_range]
          left; right
          refine ⟨a, ha, Or.inr ?_⟩
          refine ⟨(φ[q]'hqlt, q), ?_, ?_⟩
          · rw [List.mem_zipIdx_iff_getElem?]
            simp [hqlt]
          · dsimp only
            exact List.mem_map.2 ⟨lit, hlitm, rfl⟩
        · simp only [List.mem_append, List.mem_singleton] at hl
          rcases hl with hb | rfl
          · exact Or.inl hb
          · exact Or.inr (mem_satClause_iff.2 ⟨lit.1, hlitv, by rw [hpol]⟩)
    choose axf haxf_mem haxf_sub using hex_ax
    let axList : List (Clause ℕ) := (List.finRange (2 ^ kq)).map fun q => axf q.val q.isLt
    obtain ⟨ls1, hp1, hsub1, hax1, hlen1, hbw1⟩ :=
      isProof_add_axioms part hax_bw axList
        (fun c hc => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hc
          exact haxf_mem q.val q.isLt)
        ls hp
    have hbw_all1 : ∀ c ∈ ls1, clauseBlockWidth part c ≤ 2 := fun c hc =>
      (hbw1 c hc).elim (hbw c) id
    obtain ⟨ls2, c₀, hp2, hsub2, hlen2, hbw2, hc₀m, hc₀sub⟩ :=
      resolve_bits_tree part baseQ (satClause n m b t α) kq
        (fun k' val' c hc hk' =>
          (clauseBlockWidth_le_one_of_eq (t := t) fun l hl => by
            rcases hc l hl with hb | hT
            · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
              simpa [baseQ, varQ, Nat.add_assoc] using
                varQ_div_blockSize (n := n) (b := b) (t := t) (lt_of_lt_of_le hj hk')
            · obtain ⟨v, hv, rfl⟩ := mem_satClause_iff.1 hT
              exact varD_div_blockSize hv (α v)).trans (by omega))
        kq le_rfl ls1 hp1
        (fun q hq => ⟨axf q hq,
          hax1 _ (List.mem_map.2 ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩),
          haxf_sub q hq⟩)
    refine ⟨ls2, c₀, hp2, fun c hc => hsub2 c (hsub1 c hc), ?_, ?_, hc₀m, hc₀sub⟩
    · have haxlen : axList.length = 2 ^ kq := by simp [axList]
      omega
    · intro c hc
      exact (hbw2 c hc).elim (hbw_all1 c) id
  -- Collect all `L` leaf blocks
  have hleaves_all : ∀ (s : ℕ) (_ : s ≤ L),
      ∃ ls : List (Clause ℕ),
        Φ.IsProof ls ∧
        ls.length ≤ 4 * s * m ∧
        (∀ c ∈ ls, clauseBlockWidth part c ≤ 2) ∧
        (∀ a < s, ∃ c ∈ ls, ∀ l ∈ c, l ∈ satClause n m b (childBlock L (n - 1) a) α) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨[], CNF.IsProof.nil, by simp, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => by omega⟩
    | succ s ihs =>
      intro hs
      obtain ⟨ls, hp, hlen, hbw, hdone⟩ := ihs (Nat.le_of_lt hs)
      obtain ⟨ls', c₀, hp', hsub', hlen', hbw', hc₀m, hc₀sub⟩ := hleaf_step s hs ls hp hbw
      refine ⟨ls', hp', ?_, hbw', fun a ha => ?_⟩
      · have hmul : 4 * (s + 1) * m = 4 * s * m + 4 * m := by ring
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | rfl
        · obtain ⟨c, hcm, hcsub⟩ := hdone a hlt
          exact ⟨c, hsub' c hcm, hcsub⟩
        · exact ⟨c₀, hc₀m, hc₀sub⟩
  -- Step 2: Internal step for block `t` at level `d < n` given all `L` children at `d + 1`.
  have hinner_one : ∀ (d : ℕ) (_ : d < n) (t : ℕ) (_ : t ∈ levelBlocks L d)
      (ls : List (Clause ℕ)),
      Φ.IsProof ls →
      (∀ c ∈ ls, clauseBlockWidth part c ≤ 2) →
      (∀ a < L, ∃ c ∈ ls, ∀ l ∈ c, l ∈ satClause n m b (childBlock L d a) α) →
      ∃ (ls' : List (Clause ℕ)) (c₀ : Clause ℕ),
        Φ.IsProof ls' ∧
        (∀ c ∈ ls, c ∈ ls') ∧
        ls'.length ≤ ls.length + (2 * L * (n + 2) + 4 * L) ∧
        (∀ c ∈ ls', clauseBlockWidth part c ≤ 2) ∧
        c₀ ∈ ls' ∧
        (∀ l ∈ c₀, l ∈ satClause n m b t α) := by
    intro d hd t ht ls hp hbw hchildren
    set kL := amBitsL b
    -- Pick pointer `p₁` if `α d = false`, else `p₂`
    let base : ℕ := if α d = false then varP1 n m b t 0 else varP2 n m b t 0
    have hbase_div : ∀ j < kL, (base + j) / ℓ = t := by
      intro j hj
      dsimp only [base]
      split_ifs
      · simpa [varP1, Nat.add_assoc] using varP1_div_blockSize (n := n) (m := m) (t := t) hj
      · simpa [varP2, Nat.add_assoc] using varP2_div_blockSize (n := n) (m := m) (t := t) hj
    -- Step 2a: For each `a < L`, derive a subclause of `bitsNe base kL a ++ Sat_α(t)`
    have hstep_a : ∀ (a : ℕ) (_ : a < L) (ls₁ : List (Clause ℕ)),
        Φ.IsProof ls₁ →
        (∀ c ∈ ls₁, clauseBlockWidth part c ≤ 2) →
        (∃ c ∈ ls₁, ∀ l ∈ c, l ∈ satClause n m b (childBlock L d a) α) →
        ∃ (ls₂ : List (Clause ℕ)) (cₐ : Clause ℕ),
          Φ.IsProof ls₂ ∧
          (∀ c ∈ ls₁, c ∈ ls₂) ∧
          ls₂.length ≤ ls₁.length + 2 * n ∧
          (∀ c ∈ ls₂, clauseBlockWidth part c ≤ 2) ∧
          cₐ ∈ ls₂ ∧
          (∀ l ∈ cₐ, l ∈ bitsNe base kL a ∨ l ∈ satClause n m b t α) := by
      intro a ha ls₁ hp₁ hbw₁ ⟨cch, hcchm, hcchsub⟩
      set ch := childBlock L d a
      set T := bitsNe base kL a ++ satClause n m b t α
      -- Axiom clauses `bitsNe base kL a ++ [(varD ch v (α v), false), (varD t v (α v), true)]`
      have himp_mem : ∀ v < n,
          bitsNe base kL a ++ [(varD n m b ch v (α v), false), (varD n m b t v (α v), true)] ∈
            Φ := by
        intro v hv
        simp only [Φ, amFormula, List.mem_append, amInternalClauses, List.mem_flatMap,
          List.mem_range]
        right
        refine ⟨d, hd, t, ht, ?_⟩
        dsimp only [base]
        cases hαd : α d with
        | false =>
          simp only [↓reduceIte]
          left; right
          refine ⟨a, ha, v, hv, α v, by cases α v <;> simp, ?_⟩
          have hne : ¬ (v = d ∧ α v = true) := by rintro ⟨rfl, h⟩; rw [hαd] at h; cases h
          simp [hne, ch, m, kL, L]
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          right
          refine ⟨a, ha, v, hv, α v, by cases α v <;> simp, ?_⟩
          have hne : ¬ (v = d ∧ α v = false) := by rintro ⟨rfl, h⟩; rw [hαd] at h; cases h
          simp [hne, ch, m, kL, L]
      let impList : List (Clause ℕ) := (List.range n).map fun v =>
        bitsNe base kL a ++ [(varD n m b ch v (α v), false), (varD n m b t v (α v), true)]
      obtain ⟨lsA, hpA, hsubA, himpA, hlenA, hbwA⟩ :=
        isProof_add_axioms part hax_bw impList
          (fun c hc => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
            exact himp_mem v (List.mem_range.1 hv))
          ls₁ hp₁
      have hbwA_all : ∀ c ∈ lsA, clauseBlockWidth part c ≤ 2 := fun c hc =>
        (hbwA c hc).elim (hbw₁ c) id
      let Svars : List ℕ := (List.range n).map fun v => varD n m b ch v (α v)
      have hT_part : ∀ l ∈ T, part l.1 = t := by
        intro l hl
        simp only [T, List.mem_append] at hl
        rcases hl with hb | hsatl
        · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
          exact hbase_div j hj
        · obtain ⟨v, hv, rfl⟩ := mem_satClause_iff.1 hsatl
          exact varD_div_blockSize hv (α v)
      have hS_part : ∀ u ∈ Svars, part u = ch := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        exact varD_div_blockSize (List.mem_range.1 hv) (α v)
      obtain ⟨lsB, cₐ, hpB, hsubB, hlenB, hbwB, hcₐm, hcₐT⟩ :=
        resolve_elim_pos part ch t T hT_part Svars hS_part lsA cch hpA (hsubA cch hcchm)
          (fun l hl => by
            obtain ⟨v, hv, rfl⟩ := mem_satClause_iff.1 (hcchsub l hl)
            exact Or.inl ⟨varD n m b ch v (α v),
              List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩, rfl⟩)
          (fun u hu => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
            have hvn : v < n := List.mem_range.1 hv
            refine ⟨bitsNe base kL a ++
                [(varD n m b ch v (α v), false), (varD n m b t v (α v), true)],
              himpA _ (List.mem_map.2 ⟨v, hv, rfl⟩), fun l hl => ?_⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with hb | rfl | rfl
            · exact Or.inr (List.mem_append_left _ hb)
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ (mem_satClause_iff.2 ⟨v, hvn, rfl⟩)))
      refine ⟨lsB, cₐ, hpB, fun c hc => hsubB c (hsubA c hc), ?_, ?_, hcₐm, fun l hl => ?_⟩
      · have h1 : impList.length = n := by simp [impList]
        have h2 : Svars.length = n := by simp [Svars]
        omega
      · intro c hc; exact (hbwB c hc).elim (hbwA_all c) id
      · exact List.mem_append.1 (hcₐT l hl)
    -- Step 2b: Loop `a = 0 .. L - 1`
    have hloop_a : ∀ (s : ℕ) (_ : s ≤ L),
        ∃ ls₁ : List (Clause ℕ),
          Φ.IsProof ls₁ ∧
          (∀ c ∈ ls, c ∈ ls₁) ∧
          ls₁.length ≤ ls.length + s * (2 * n) ∧
          (∀ c ∈ ls₁, clauseBlockWidth part c ≤ 2) ∧
          (∀ a < s, ∃ c ∈ ls₁, ∀ l ∈ c, l ∈ bitsNe base kL a ∨ l ∈ satClause n m b t α) := by
      intro s
      induction s with
      | zero =>
        intro _
        exact ⟨ls, hp, fun _ h => h, by simp, hbw, fun _ h => by omega⟩
      | succ s ihs =>
        intro hs
        obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hbw₁, hdone₁⟩ := ihs (Nat.le_of_lt hs)
        obtain ⟨cch, hcchm, hcchsub⟩ := hchildren s hs
        obtain ⟨ls₂, cₛ, hp₂, hsub₂, hlen₂, hbw₂, hcₛm, hcₛsub⟩ :=
          hstep_a s hs ls₁ hp₁ hbw₁ ⟨cch, hsub₁ cch hcchm, hcchsub⟩
        refine ⟨ls₂, hp₂, fun c hc => hsub₂ c (hsub₁ c hc), ?_, hbw₂, fun a ha => ?_⟩
        · have hmul : (s + 1) * (2 * n) = s * (2 * n) + 2 * n := Nat.succ_mul _ _
          omega
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | rfl
          · obtain ⟨c, hcm, hcsub⟩ := hdone₁ a hlt
            exact ⟨c, hsub₂ c hcm, hcsub⟩
          · exact ⟨cₛ, hcₛm, hcₛsub⟩
    obtain ⟨lsA, hpA, hsubA, hlenA, hbwA, hdoneA⟩ := hloop_a L le_rfl
    -- Add out-of-range pointer axioms `bitsNe base kL a` for `L ≤ a < 2 ^ kL`
    let oobList : List (Clause ℕ) :=
      ((List.range (2 ^ kL)).filter fun a => decide (L ≤ a)).map fun a => bitsNe base kL a
    have hoob_mem : ∀ c ∈ oobList, c ∈ Φ := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      simp only [Φ, amFormula, List.mem_append, amInternalClauses, List.mem_flatMap,
        List.mem_range]
      right
      refine ⟨d, hd, t, ht, ?_⟩
      dsimp only [base]
      cases α d with
      | false =>
        simp only [↓reduceIte]
        left; left; left
        exact List.mem_map.2 ⟨a, ha, rfl⟩
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        left; left; right
        exact List.mem_map.2 ⟨a, ha, rfl⟩
    obtain ⟨lsB, hpB, hsubB, hoobB, hlenB, hbwB⟩ :=
      isProof_add_axioms part hax_bw oobList hoob_mem lsA hpA
    have hbwB_all : ∀ c ∈ lsB, clauseBlockWidth part c ≤ 2 := fun c hc =>
      (hbwB c hc).elim (hbwA c) id
    obtain ⟨lsC, c₀, hpC, hsubC, hlenC, hbwC, hc₀m, hc₀sub⟩ :=
      resolve_bits_tree part base (satClause n m b t α) kL
        (fun k' val' c hc hk' =>
          (clauseBlockWidth_le_one_of_eq (t := t) fun l hl => by
            rcases hc l hl with hb | hT
            · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
              exact hbase_div j (lt_of_lt_of_le hj hk')
            · obtain ⟨v, hv, rfl⟩ := mem_satClause_iff.1 hT
              exact varD_div_blockSize hv (α v)).trans (by omega))
        kL le_rfl lsB hpB
        (fun a ha => by
          by_cases haL : a < L
          · obtain ⟨c, hcm, hcsub⟩ := hdoneA a haL
            exact ⟨c, hsubB c hcm, hcsub⟩
          · refine ⟨bitsNe base kL a, hoobB _ (List.mem_map.2 ⟨a,
              List.mem_filter.2 ⟨List.mem_range.2 ha, decide_eq_true (by omega)⟩, rfl⟩),
              fun _ hl => Or.inl hl⟩)
    refine ⟨lsC, c₀, hpC, fun c hc => hsubC c (hsubB c (hsubA c hc)), ?_, ?_, hc₀m, hc₀sub⟩
    · have hooblen : oobList.length ≤ 2 ^ kL := by
        simp only [oobList, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      have hcost : L * (2 * n) + 2 ^ kL + 2 ^ kL ≤ 2 * L * (n + 2) + 4 * L := by
        have : L * (2 * n) = 2 * L * n := by ring
        nlinarith
      omega
    · intro c hc; exact (hbwC c hc).elim (hbwB_all c) id
  -- Step 3: Process levels from `n - 1` down to `0`
  let BlockCost := 2 * L * (n + 2) + 4 * L
  have hlevels : ∀ (r : ℕ) (_ : r ≤ n - 1),
      ∃ ls : List (Clause ℕ),
        Φ.IsProof ls ∧
        ls.length ≤ 4 * L * m + r * L * BlockCost ∧
        (∀ c ∈ ls, clauseBlockWidth part c ≤ 2) ∧
        (∀ a < L, ∃ c ∈ ls, ∀ l ∈ c,
          l ∈ satClause n m b (childBlock L (n - 1 - r) a) α) := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨ls, hp, hlen, hbw, hdone⟩ := hleaves_all L le_rfl
      exact ⟨ls, hp, by simpa using hlen, hbw, by simpa using hdone⟩
    | succ r ihr =>
      intro hr
      obtain ⟨ls, hp, hlen, hbw, hch⟩ := ihr (Nat.le_of_lt hr)
      have hd_pos : 1 ≤ n - 1 - r := by omega
      have hd_lt : n - 1 - r < n := by omega
      have hd_eq : n - 1 - r - 1 = n - 1 - (r + 1) := by omega
      have hd_succ : n - 1 - r = (n - 1 - r - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      have hinner_loop : ∀ (s : ℕ) (_ : s ≤ L),
          ∃ ls₁ : List (Clause ℕ),
            Φ.IsProof ls₁ ∧
            (∀ c ∈ ls, c ∈ ls₁) ∧
            ls₁.length ≤ ls.length + s * BlockCost ∧
            (∀ c ∈ ls₁, clauseBlockWidth part c ≤ 2) ∧
            (∀ a < s, ∃ c ∈ ls₁, ∀ l ∈ c,
              l ∈ satClause n m b (childBlock L (n - 1 - r - 1) a) α) := by
        intro s
        induction s with
        | zero =>
          intro _
          exact ⟨ls, hp, fun _ h => h, by simp, hbw, fun _ h => by omega⟩
        | succ s ihs =>
          intro hs
          obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hbw₁, hdone₁⟩ := ihs (Nat.le_of_lt hs)
          have ht_mem : childBlock L (n - 1 - r - 1) s ∈ levelBlocks L (n - 1 - r) := by
            obtain ⟨d', hd'⟩ : ∃ d', n - 1 - r = d' + 1 := ⟨n - 1 - r - 1, hd_succ⟩
            rw [hd']; simp only [levelBlocks, List.mem_map, List.mem_range, Nat.add_sub_cancel]
            exact ⟨s, hs, rfl⟩
          obtain ⟨ls₂, cₛ, hp₂, hsub₂, hlen₂, hbw₂, hcₛm, hcₛsub⟩ :=
            hinner_one (n - 1 - r) hd_lt (childBlock L (n - 1 - r - 1) s) ht_mem ls₁ hp₁ hbw₁
              (fun a ha => by
                obtain ⟨c, hcm, hcsub⟩ := hch a ha
                exact ⟨c, hsub₁ c hcm, hcsub⟩)
          refine ⟨ls₂, hp₂, fun c hc => hsub₂ c (hsub₁ c hc), ?_, hbw₂, fun a ha => ?_⟩
          · have hmul : (s + 1) * BlockCost = s * BlockCost + BlockCost := Nat.succ_mul _ _
            omega
          · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | rfl
            · obtain ⟨c, hcm, hcsub⟩ := hdone₁ a hlt
              exact ⟨c, hsub₂ c hcm, hcsub⟩
            · exact ⟨cₛ, hcₛm, hcₛsub⟩
      obtain ⟨ls₁, hp₁, _, hlen₁, hbw₁, hdone₁⟩ := hinner_loop L le_rfl
      refine ⟨ls₁, hp₁, ?_, hbw₁, by simpa only [hd_eq] using hdone₁⟩
      have hmul : (r + 1) * L * BlockCost = r * L * BlockCost + L * BlockCost := by ring
      omega
  obtain ⟨ls_lvl1, hp1, hlen1, hbw1, hch0⟩ := hlevels (n - 1) le_rfl
  have hsub0 : n - 1 - (n - 1) = 0 := Nat.sub_self _
  rw [hsub0] at hch0
  -- Step 4: Derive a subclause of `Sat_α(0)` at root block `0`, then resolve with root unit axioms
  obtain ⟨ls_root, c_root, hproot, _, hlen_root, hbw_root, hcroot_m, hcroot_sub⟩ :=
    hinner_one 0 (by omega) 0 (by simp [levelBlocks]) ls_lvl1 hp1 hbw1 hch0
  let rootUnits : List (Clause ℕ) := (List.range n).map fun v => [(varD n m b 0 v (α v), false)]
  have hru_mem : ∀ c ∈ rootUnits, c ∈ Φ := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    simp only [Φ, amFormula, List.mem_append, amRootClauses, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    left; left
    refine ⟨v, List.mem_range.1 hv, ?_⟩
    cases α v <;> simp [m]
  obtain ⟨ls_ru, hp_ru, hsub_ru, hru_in, hlen_ru, hbw_ru⟩ :=
    isProof_add_axioms part hax_bw rootUnits hru_mem ls_root hproot
  have hbw_ru_all : ∀ c ∈ ls_ru, clauseBlockWidth part c ≤ 2 := fun c hc =>
    (hbw_ru c hc).elim (hbw_root c) id
  let Sroot : List ℕ := (List.range n).map fun v => varD n m b 0 v (α v)
  obtain ⟨ls_fin, c_empty, hp_fin, _, hlen_fin, hbw_fin, hcempty_m, hcempty_sub⟩ :=
    resolve_elim_pos part 0 0 [] (fun _ h => (List.not_mem_nil h).elim) Sroot
      (fun u hu => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        exact varD_div_blockSize (List.mem_range.1 hv) (α v))
      ls_ru c_root hp_ru (hsub_ru c_root hcroot_m)
      (fun l hl => by
        obtain ⟨v, hv, rfl⟩ := mem_satClause_iff.1 (hcroot_sub l hl)
        exact Or.inl ⟨varD n m b 0 v (α v), List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩, rfl⟩)
      (fun u hu => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        exact ⟨[(varD n m b 0 v (α v), false)],
          hru_in _ (List.mem_map.2 ⟨v, hv, rfl⟩),
          fun l hl => Or.inl (List.mem_singleton.1 hl)⟩)
  have hnil : c_empty = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    List.not_mem_nil (hcempty_sub l hl)
  subst hnil
  refine ⟨ls_fin, hp_fin, hcempty_m, ?_, fun c hc => (hbw_fin c hc).elim (hbw_ru_all c) id⟩
  have hru_len : rootUnits.length = n := by simp [rootUnits]
  have hSr_len : Sroot.length = n := by simp [Sroot]
  have hbc : ((n - 1) * L + 1) * BlockCost ≤ (n * L + 1) * BlockCost :=
    Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right L (Nat.sub_le n 1); omega)
  have hbc_eq : (n - 1) * L * BlockCost + BlockCost = ((n - 1) * L + 1) * BlockCost := by ring
  have hBC : BlockCost = 2 * L * (n + 2) + 4 * L := rfl
  rw [← hBC]
  omega


end AMFormula

end Papers.lipics_mfcs_2022_59

end
