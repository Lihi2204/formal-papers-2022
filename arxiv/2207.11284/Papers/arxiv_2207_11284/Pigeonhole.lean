module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Naifeng Zhang, Marijn J. H.
   Heule, "Towards the shortest DRAT proof of the Pigeonhole Principle", arXiv:2207.11284,
   https://arxiv.org/abs/2207.11284. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Papers.arxiv_2207_11284.DRAT
import Mathlib.Data.List.Range

/-!
# Pigeonhole Principle Embedding and Shared DRAT Reduction Lemmas

This module connects the standard Pigeonhole Principle CNF encoding `PHP(n)` from Section 2.3 of
Grosof, Zhang, and Heule (`arXiv:2207.11284`) directly to `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`
via an injective variable embedding into `PHPVar`, and proves the shared recursive-reduction lemmas
used by both Grosof–Zhang–Heule's $O(n^3)$ DRAT proof and Cook's $O(n^4)$ DRAT proof.

## Main definitions

* `Papers.arxiv_2207_11284.PHPVar`: indexed variable family `x level p h` (pigeon `p` in hole `h`
  at recursion level `level`) and `y level g h` (AMO auxiliary variable for group `g`, hole `h` at
  level `level`).
* `Papers.arxiv_2207_11284.phpCNF`: `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` embedded at level
  `n` via `phpEmbed n`.
* `Papers.arxiv_2207_11284.defNeg1`, `defNeg2`, `defPos1`, `defPos2`, `baseDefClauses`,
  `baseDefClausesOpt`: Cook's base-variable definition clauses (equations (2)–(6) of
  `arXiv:2207.11284`).
* `Papers.arxiv_2207_11284.levelPigeonClause`: the "pigeon `p` is in some hole" clause at level
  `k`.
* `Papers.arxiv_2207_11284.HasLevelAMOProp`: unit-propagation invariant asserting that forcing
  `+x(k, a, h)` propagates `¬x(k, b, h)` for all `b ≠ a`.

## Main results

* `Papers.arxiv_2207_11284.satisfiable_phpCNF_iff`: equisatisfiability with
  `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`.
* `Papers.arxiv_2207_11284.phpCNF_length`: exact clause count `(n + 1) + n * (n * (n + 1) / 2)`.
* `Papers.arxiv_2207_11284.eval_baseDefClauses_iff`: exact Boolean semantics of Cook's definition
  `x'_{ph} ↔ x_{ph} ∨ (x_{(k+1)h} ∧ x_{p(k+1)})`.
* `Papers.arxiv_2207_11284.validDRATSteps_allBaseDefClausesFull` and
  `validDRATSteps_allBaseDefClausesOpt`: RAT validity of introducing all base variables at level
  `k`.
* `Papers.arxiv_2207_11284.isRUP_levelPigeonClause` and `validDRATSteps_allLevelPigeonClauses`:
  RUP validity of deriving all "each pigeon is in a hole" clauses at level `k` (Section 4.4).
* `Papers.arxiv_2207_11284.isRUP_nil_of_level1`: final empty-clause RUP derivation at level `1`.
-/

public section

namespace Papers.arxiv_2207_11284

open Cslib.Logic.PL

/-- Variables occurring across all recursion levels of the PHP DRAT proofs:
* `x level p h` represents pigeon `p ∈ {0, ..., level}` in hole `h ∈ {0, ..., level - 1}` at
  recursion level `level` (corresponding to `x_{p, h+1}` at iteration `level` in the paper);
* `y level g h` represents the auxiliary AMO variable for group `g` and hole `h` at level `level`.
-/
inductive PHPVar where
  /-- Base pigeon-hole variable at recursion level `level`, pigeon `p`, hole `h`. -/
  | x (level p h : ℕ)
  /-- Auxiliary AMO variable at recursion level `level`, group `g`, hole `h`. -/
  | y (level g h : ℕ)
  deriving Repr

/-- Kernel-reducible decidable equality for `PHPVar`. -/
instance instDecidableEqPHPVar : DecidableEq PHPVar
  | .x l₁ p₁ h₁, .x l₂ p₂ h₂ =>
    if hl : l₁ = l₂ then
      if hp : p₁ = p₂ then
        if hh : h₁ = h₂ then isTrue (by subst hl hp hh; rfl)
        else isFalse (by intro h; injection h; exact hh ‹_›)
      else isFalse (by intro h; injection h; exact hp ‹_›)
    else isFalse (by intro h; injection h; exact hl ‹_›)
  | .y l₁ g₁ h₁, .y l₂ g₂ h₂ =>
    if hl : l₁ = l₂ then
      if hg : g₁ = g₂ then
        if hh : h₁ = h₂ then isTrue (by subst hl hg hh; rfl)
        else isFalse (by intro h; injection h; exact hh ‹_›)
      else isFalse (by intro h; injection h; exact hg ‹_›)
    else isFalse (by intro h; injection h; exact hl ‹_›)
  | .x _ _ _, .y _ _ _ => isFalse (by intro h; cases h)
  | .y _ _ _, .x _ _ _ => isFalse (by intro h; cases h)

/-- The recursion level of a `PHPVar`. -/
@[expose] def PHPVar.level : PHPVar → ℕ
  | .x k _ _ => k
  | .y k _ _ => k

@[simp] theorem PHPVar.level_x (k p h : ℕ) : (PHPVar.x k p h).level = k := rfl

@[simp] theorem PHPVar.level_y (k g h : ℕ) : (PHPVar.y k g h).level = k := rfl

/-- Every literal occurring in `F` has recursion level strictly greater than `k`. -/
@[expose] def AllVarsAbove (F : CNF PHPVar) (k : ℕ) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, k < l.1.level

/-- Every literal occurring in `F` has recursion level at least `k`. -/
@[expose] def AllVarsGe (F : CNF PHPVar) (k : ℕ) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, k ≤ l.1.level

theorem allVarsAbove_of_allVarsGe {F : CNF PHPVar} {k : ℕ} (h : AllVarsGe F (k + 1)) :
    AllVarsAbove F k := fun c hc l hl ↦ h c hc l hl

theorem allVarsGe_append {F G : CNF PHPVar} {k : ℕ}
    (hF : AllVarsGe F k) (hG : AllVarsGe G k) : AllVarsGe (F ++ G) k := fun c hc l hl ↦
  (List.mem_append.mp hc).elim (fun h ↦ hF c h l hl) (fun h ↦ hG c h l hl)

private theorem sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

/-! ### Embedding of `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` -/

/-- Injective embedding of `Fin (n + 1) × Fin n` into level-`n` base variables of `PHPVar`. -/
@[expose] def phpEmbed (n : ℕ) : Fin (n + 1) × Fin n → PHPVar :=
  fun p ↦ .x n p.1.val p.2.val

/-- `phpEmbed n` is injective. -/
theorem phpEmbed_injective (n : ℕ) : Function.Injective (phpEmbed n) := by
  rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
  simp only [phpEmbed, PHPVar.x.injEq, true_and] at heq
  exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)

/-- The standard Pigeonhole Principle formula `PHP(n)` (`main.tex:276-294`), defined by relabeling
`Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` along `phpEmbed n`. -/
@[expose] def phpCNF (n : ℕ) : CNF PHPVar :=
  (CNF.pigeonhole (n + 1) n).relabel (phpEmbed n)

/-- `phpCNF n` is equisatisfiable with `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`. -/
theorem satisfiable_phpCNF_iff (n : ℕ) :
    (phpCNF n).Satisfiable ↔ (CNF.pigeonhole (n + 1) n).Satisfiable :=
  CNF.satisfiable_relabel (phpEmbed_injective n) (CNF.pigeonhole (n + 1) n)

/-- The "pigeon `p` is in some hole" clause at level `k`:
`x(k, p, 0) ∨ x(k, p, 1) ∨ ... ∨ x(k, p, k - 1)`. -/
@[expose] def levelPigeonClause (k p : ℕ) : Clause PHPVar :=
  (List.range k).map fun h ↦ (.x k p h, true)

/-- The standard pairwise hole clause at level `k`: `¬x(k, p, h) ∨ ¬x(k, q, h)`. -/
@[expose] def levelHoleClause (k p q h : ℕ) : Clause PHPVar :=
  [(.x k p h, false), (.x k q h, false)]

theorem levelPigeonClause_nodup (k p : ℕ) : (levelPigeonClause k p).Nodup := by
  refine List.Nodup.map (fun a b hab ↦ ?_) List.nodup_range
  simpa using hab

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp

/-- Every pigeon clause `levelPigeonClause n p` (`p ≤ n`) belongs to `phpCNF n`. -/
theorem mem_phpCNF_levelPigeonClause {n p : ℕ} (hp : p ≤ n) :
    levelPigeonClause n p ∈ phpCNF n := by
  have hp' : p < n + 1 := Nat.lt_succ_of_le hp
  have hmem : CNF.pigeonClause n (⟨p, hp'⟩ : Fin (n + 1)) ∈ CNF.pigeonhole (n + 1) n :=
    CNF.mem_pigeonhole.mpr (Or.inl ⟨⟨p, hp'⟩, rfl⟩)
  have hrel : (CNF.pigeonClause n (⟨p, hp'⟩ : Fin (n + 1))).relabel (phpEmbed n) =
      levelPigeonClause n p := by
    simp only [CNF.pigeonClause, Clause.relabel, levelPigeonClause, List.map_map]
    rw [← map_val_finRange n, List.map_map]
    rfl
  rw [← hrel]
  exact List.mem_map_of_mem hmem

/-- Every pairwise hole clause `levelHoleClause n p q h` (`p < q ≤ n`, `h < n`) belongs to
`phpCNF n`. -/
theorem mem_phpCNF_levelHoleClause {n p q h : ℕ} (hpq : p < q) (hq : q ≤ n) (hh : h < n) :
    levelHoleClause n p q h ∈ phpCNF n := by
  have hp' : p < n + 1 := by omega
  have hq' : q < n + 1 := Nat.lt_succ_of_le hq
  have hmem : CNF.holeClause (⟨p, hp'⟩ : Fin (n + 1)) ⟨q, hq'⟩ ⟨h, hh⟩ ∈
      CNF.pigeonhole (n + 1) n :=
    CNF.mem_pigeonhole.mpr (Or.inr ⟨⟨p, hp'⟩, ⟨q, hq'⟩, ⟨h, hh⟩, hpq, rfl⟩)
  have hrel : (CNF.holeClause (⟨p, hp'⟩ : Fin (n + 1)) ⟨q, hq'⟩ ⟨h, hh⟩).relabel (phpEmbed n) =
      levelHoleClause n p q h := rfl
  rw [← hrel]
  exact List.mem_map_of_mem hmem

/-- Every literal of `phpCNF n` sits at recursion level `n`. -/
theorem level_eq_of_mem_phpCNF {n : ℕ} {c : Clause PHPVar} (hc : c ∈ phpCNF n)
    {l : Literal PHPVar} (hl : l ∈ c) : l.1.level = n := by
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
  rfl

/-- All variables of `phpCNF n` have level `≥ n`. -/
theorem allVarsGe_phpCNF (n : ℕ) : AllVarsGe (phpCNF n) n :=
  fun _ hc _ hl ↦ le_of_eq (level_eq_of_mem_phpCNF hc hl).symm

/-- For `n ≥ 1`, the empty clause `[]` does not belong to `phpCNF n`. -/
theorem nil_notMem_phpCNF {n : ℕ} (hn : 1 ≤ n) : [] ∉ phpCNF n := by
  intro hnil
  obtain ⟨c, hc, hrel⟩ := List.mem_map.mp hnil
  have hlen : c.length = 0 := by
    have := congrArg List.length hrel
    simpa using this
  rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, -, rfl⟩
  · simp at hlen
    omega
  · simp at hlen

private theorem length_filter_finRange_gt (m : ℕ) (i : Fin m) :
    ((List.finRange m).filter (i < ·)).length = m - 1 - i.val := by
  have h1 : (List.finRange m).filter (i < ·) =
      ((List.finRange m).filter fun j ↦ decide (i.val < j.val)) := rfl
  rw [h1]
  have hmap : (((List.finRange m).filter fun j ↦ decide (i.val < j.val)).map Fin.val) =
      (List.range m).filter (fun j ↦ decide (i.val < j)) := by
    rw [← map_val_finRange m, List.filter_map]
    rfl
  rw [← List.length_map (f := Fin.val), hmap]
  have hgen : ∀ k a : ℕ, ((List.range k).filter (fun j ↦ decide (a < j))).length =
      k - (a + 1) := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h
        simp; omega
      · simp only [decide_eq_true_eq] at h
        simp; omega
  rw [hgen m i.val]
  omega

private theorem two_mul_sum_range_sub (m : ℕ) :
    2 * ((List.range m).map fun i ↦ m - 1 - i).sum = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmap : (List.range (m + 1)).map (fun i ↦ m - i) =
        m :: (List.range m).map (fun i ↦ m - 1 - i) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.sub_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply]
      omega
    have hsub : (fun i ↦ m + 1 - 1 - i) = (fun i ↦ m - i) := by
      funext i; omega
    rw [hsub, hmap, List.sum_cons, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hmul : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
        calc (k + 1 + 1) * (k + 1) = (k + 2) * (k + 1) := rfl
          _ = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
          _ = 2 * (k + 1) + (k + 1) * k := by rw [Nat.add_comm, Nat.mul_comm k (k + 1)]
      omega

private theorem sum_range_sub (m : ℕ) :
    ((List.range m).map fun i ↦ m - 1 - i).sum = m * (m - 1) / 2 := by
  have h := two_mul_sum_range_sub m
  omega

/-- Exact clause count of the standard Pigeonhole Principle formula `PHP(n)`:
`(n + 1)` pigeon clauses plus `n * n(n + 1)/2` pairwise hole clauses (`main.tex:295`). -/
theorem phpCNF_length (n : ℕ) :
    (phpCNF n).length = (n + 1) + n * (n * (n + 1) / 2) := by
  simp only [phpCNF, CNF.relabel, List.length_map, CNF.pigeonhole, List.length_append,
    List.length_finRange, List.length_flatMap]
  congr 1
  have hinner : ((List.finRange (n + 1)).map fun i ↦
      ((List.finRange (n + 1)).filter fun x ↦ decide (i < x)).length).sum =
      n * (n + 1) / 2 := by
    have h1 : ((List.finRange (n + 1)).map fun i ↦
          ((List.finRange (n + 1)).filter fun x ↦ decide (i < x)).length) =
        (List.range (n + 1)).map (fun i ↦ n + 1 - 1 - i) := by
      rw [← map_val_finRange (n + 1), List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      exact length_filter_finRange_gt (n + 1) i
    rw [h1, sum_range_sub (n + 1), Nat.add_sub_cancel, Nat.mul_comm]
  have houter : ((List.finRange n).map fun _ ↦
      ((List.finRange (n + 1)).map fun i ↦
        ((List.finRange (n + 1)).filter fun x ↦ decide (i < x)).length).sum) =
      (List.finRange n).map fun _ ↦ n * (n + 1) / 2 :=
    List.map_congr_left fun _ _ ↦ hinner
  rw [houter, sum_map_const, List.length_finRange]

/-! ### Base Variable Definition Clauses (`main.tex:501-519`) -/

/-- Clause (3) of `arXiv:2207.11284`: `¬x'_{ph} ∨ x_{ph} ∨ x_{p(k+1)}`. -/
@[expose] def defNeg1 (k p h : ℕ) : Clause PHPVar :=
  [(.x k p h, false), (.x (k + 1) p h, true), (.x (k + 1) p k, true)]

/-- Clause (4) of `arXiv:2207.11284`: `¬x'_{ph} ∨ x_{ph} ∨ x_{(k+1)h}`. -/
@[expose] def defNeg2 (k p h : ℕ) : Clause PHPVar :=
  [(.x k p h, false), (.x (k + 1) p h, true), (.x (k + 1) (k + 1) h, true)]

/-- Clause (5) of `arXiv:2207.11284`: `x'_{ph} ∨ ¬x_{ph}`. -/
@[expose] def defPos1 (k p h : ℕ) : Clause PHPVar :=
  [(.x k p h, true), (.x (k + 1) p h, false)]

/-- Clause (6) of `arXiv:2207.11284`: `x'_{ph} ∨ ¬x_{p(k+1)} ∨ ¬x_{(k+1)h}`. -/
@[expose] def defPos2 (k p h : ℕ) : Clause PHPVar :=
  [(.x k p h, true), (.x (k + 1) p k, false), (.x (k + 1) (k + 1) h, false)]

/-- All 4 definition clauses for base variable `x(k, p, h)` (used in Cook's proof and for
`p < k` in Grosof–Zhang–Heule's proof). -/
@[expose] def baseDefClauses (k p h : ℕ) : CNF PHPVar :=
  [defNeg1 k p h, defNeg2 k p h, defPos1 k p h, defPos2 k p h]

/-- Optimized base-variable definition clauses for `x(k, p, h)`: 4 clauses when `p < k`, and only
the 2 positive clauses when `p = k` (`main.tex:511-519`). -/
@[expose] def baseDefClausesOpt (k p h : ℕ) : CNF PHPVar :=
  if p < k then baseDefClauses k p h else [defPos1 k p h, defPos2 k p h]

/-- Full list of base-variable definition clauses at level `k` (all 4 clauses per `(p, h)`). -/
@[expose] def allBaseDefClausesFull (k : ℕ) : CNF PHPVar :=
  (List.range k).flatMap fun h ↦
    (List.range (k + 1)).flatMap fun p ↦ baseDefClauses k p h

/-- Optimized list of base-variable definition clauses at level `k` (`(4k + 2)k` clauses;
Section 4.2.1 and Section 5.1 of `arXiv:2207.11284`). -/
@[expose] def allBaseDefClausesOpt (k : ℕ) : CNF PHPVar :=
  (List.range k).flatMap fun h ↦
    (List.range (k + 1)).flatMap fun p ↦ baseDefClausesOpt k p h

/-- Exact Boolean semantics of Cook's definition (`eq:cook-definition`, `main.tex:304` & `495`):
the 4 clauses of `baseDefClauses k p h` hold under `σ` iff
`σ (x k p h) = (σ (x (k+1) p h) || (σ (x (k+1) (k+1) h) && σ (x (k+1) p k)))`. -/
theorem eval_baseDefClauses_iff (σ : PHPVar → Bool) (k p h : ℕ) :
    (baseDefClauses k p h).eval σ = true ↔
      σ (.x k p h) =
        (σ (.x (k + 1) p h) || (σ (.x (k + 1) (k + 1) h) && σ (.x (k + 1) p k))) := by
  simp only [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Literal.eval_mk]
  cases σ (.x k p h) <;> cases σ (.x (k + 1) p h) <;>
    cases σ (.x (k + 1) p k) <;> cases σ (.x (k + 1) (k + 1) h) <;> decide

theorem defNeg1_nodup {k p h : ℕ} (hh : h < k) : (defNeg1 k p h).Nodup := by
  simp only [defNeg1, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, Prod.mk.injEq, PHPVar.x.injEq, true_and,
    not_false_eq_true, Bool.false_eq_true, and_false]
  omega

theorem defNeg2_nodup {k p h : ℕ} (hp : p ≤ k) : (defNeg2 k p h).Nodup := by
  simp only [defNeg2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, Prod.mk.injEq, PHPVar.x.injEq, true_and,
    not_false_eq_true, Bool.false_eq_true, and_false]
  omega

theorem defPos2_nodup {k p h : ℕ} (hp : p ≤ k) : (defPos2 k p h).Nodup := by
  simp only [defPos2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, Prod.mk.injEq, PHPVar.x.injEq, true_and,
    not_false_eq_true, Bool.true_eq_false, and_false]
  omega

/-- Introducing a fresh base variable `x(k, p, h)` via its 4 definition clauses is a valid
sequence of 4 tautological RAT steps. -/
theorem validDRATSteps_baseDefClauses {F : CNF PHPVar} {k p h : ℕ}
    (hh : h < k) (hfresh : ∀ c ∈ F, ∀ b, (.x k p h, b) ∉ c) :
    ValidDRATSteps F (dratAddClauses (baseDefClauses k p h)) := by
  have hnotF : ∀ c : Clause PHPVar, (∃ b, (.x k p h, b) ∈ c) → c ∉ F :=
    fun c ⟨b, hb⟩ hcF ↦ hfresh c hcF b hb
  have hne12 : defNeg2 k p h ≠ defNeg1 k p h := by
    intro heq
    simp only [defNeg2, defNeg1, List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq] at heq
    omega
  -- Step 1: defNeg1 (pivot ¬x')
  refine ⟨⟨hnotF _ ⟨false, by simp [defNeg1]⟩,
    Or.inr ⟨(.x k p h, false), isRAT_of_no_neg_occ (by simp [defNeg1])
      (fun D hD ↦ hfresh D hD true)⟩⟩, ?_⟩
  -- Step 2: defNeg2 (pivot ¬x')
  refine ⟨⟨?_, Or.inr ⟨(.x k p h, false), isRAT_of_no_neg_occ (by simp [defNeg2]) ?_⟩⟩, ?_⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnotF _ ⟨false, by simp [defNeg2]⟩, hne12⟩
  · intro D hD
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with hDF | rfl
    · exact hfresh D hDF true
    · simp [defNeg1, Std.Sat.Literal.negate]
  -- Step 3: defPos1 (pivot +x')
  refine ⟨⟨?_, Or.inr ⟨(.x k p h, true), ⟨by simp [defPos1], ?_⟩⟩⟩, ?_⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨hnotF _ ⟨true, by simp [defPos1]⟩, ?_⟩, ?_⟩ <;> simp [defPos1, defNeg1, defNeg2]
  · intro D hD hneg
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with (hDF | rfl) | rfl
    · exact absurd hneg (hfresh D hDF false)
    · refine unitImplies_of_tautology (l := (.x (k + 1) p h, true)) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [defNeg1], by simp [Std.Sat.Literal.negate]⟩)
      · exact mem_resolvent.mpr
          (Or.inl ⟨by simp [defPos1, Std.Sat.Literal.negate], by simp [Std.Sat.Literal.negate]⟩)
    · refine unitImplies_of_tautology (l := (.x (k + 1) p h, true)) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [defNeg2], by simp [Std.Sat.Literal.negate]⟩)
      · exact mem_resolvent.mpr
          (Or.inl ⟨by simp [defPos1, Std.Sat.Literal.negate], by simp [Std.Sat.Literal.negate]⟩)
  -- Step 4: defPos2 (pivot +x')
  refine ⟨⟨?_, Or.inr ⟨(.x k p h, true), ⟨by simp [defPos2], ?_⟩⟩⟩, trivial⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨⟨hnotF _ ⟨true, by simp [defPos2]⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      simp [defPos2, defPos1, defNeg1, defNeg2]
  · intro D hD hneg
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with ((hDF | rfl) | rfl) | rfl
    · exact absurd hneg (hfresh D hDF false)
    · refine unitImplies_of_tautology (l := (.x (k + 1) p k, true)) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [defNeg1], by simp [Std.Sat.Literal.negate]⟩)
      · exact mem_resolvent.mpr
          (Or.inl ⟨by simp [defPos2, Std.Sat.Literal.negate], by simp [Std.Sat.Literal.negate]⟩)
    · refine unitImplies_of_tautology (l := (.x (k + 1) (k + 1) h, true)) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [defNeg2], by simp [Std.Sat.Literal.negate]⟩)
      · exact mem_resolvent.mpr
          (Or.inl ⟨by simp [defPos2, Std.Sat.Literal.negate], by simp [Std.Sat.Literal.negate]⟩)
    · simp [defPos1, Std.Sat.Literal.negate] at hneg

/-- Introducing a fresh base variable `x(k, p, h)` via its 2 positive clauses (`p = k`
optimization) is a valid sequence of 2 vacuous RAT steps. -/
theorem validDRATSteps_baseDefClausesPos {F : CNF PHPVar} {k p h : ℕ}
    (hfresh : ∀ c ∈ F, ∀ b, (.x k p h, b) ∉ c) :
    ValidDRATSteps F (dratAddClauses [defPos1 k p h, defPos2 k p h]) := by
  have hnotF : ∀ c : Clause PHPVar, (∃ b, (.x k p h, b) ∈ c) → c ∉ F :=
    fun c ⟨b, hb⟩ hcF ↦ hfresh c hcF b hb
  refine ⟨⟨hnotF _ ⟨true, by simp [defPos1]⟩,
    Or.inr ⟨(.x k p h, true), isRAT_of_no_neg_occ (by simp [defPos1])
      (fun D hD ↦ hfresh D hD false)⟩⟩, ?_⟩
  refine ⟨⟨?_, Or.inr ⟨(.x k p h, true), isRAT_of_no_neg_occ (by simp [defPos2]) ?_⟩⟩, trivial⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnotF _ ⟨true, by simp [defPos2]⟩, by simp [defPos2, defPos1]⟩
  · intro D hD
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with hDF | rfl
    · exact hfresh D hDF false
    · simp [defPos1, Std.Sat.Literal.negate]

private theorem level_k_var_of_mem_baseDefClauses {k p h : ℕ} {c : Clause PHPVar}
    (hc : c ∈ baseDefClauses k p h) {l : Literal PHPVar} (hl : l ∈ c) (hlev : l.1.level ≤ k) :
    l.1 = .x k p h := by
  simp only [baseDefClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [defNeg1, defNeg2, defPos1, defPos2, List.mem_cons, List.not_mem_nil,
      or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;>
    first | rfl | (simp only [PHPVar.level] at hlev; omega)

private theorem level_k_var_of_mem_baseDefClausesOpt {k p h : ℕ} {c : Clause PHPVar}
    (hc : c ∈ baseDefClausesOpt k p h) {l : Literal PHPVar} (hl : l ∈ c) (hlev : l.1.level ≤ k) :
    l.1 = .x k p h := by
  unfold baseDefClausesOpt at hc
  split_ifs at hc
  · exact level_k_var_of_mem_baseDefClauses hc hl hlev
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    exact level_k_var_of_mem_baseDefClauses (by simp [baseDefClauses, hc]) hl hlev

private theorem validDRATSteps_flatMap_base {F : CNF PHPVar} (k : ℕ)
    {ι : Type*} (l : List ι) (f : ι → ℕ × ℕ) (clauses : ℕ → ℕ → CNF PHPVar)
    (hnd : (l.map f).Nodup)
    (hvalid : ∀ x ∈ l, ∀ G : CNF PHPVar,
      (∀ c ∈ G, ∀ b, (.x k (f x).1 (f x).2, b) ∉ c) →
      ValidDRATSteps G (dratAddClauses (clauses (f x).1 (f x).2)))
    (honly : ∀ x ∈ l, ∀ c ∈ clauses (f x).1 (f x).2, ∀ m ∈ c, m.1.level ≤ k →
      m.1 = .x k (f x).1 (f x).2)
    (hF : ∀ x ∈ l, ∀ c ∈ F, ∀ b, (.x k (f x).1 (f x).2, b) ∉ c) :
    ValidDRATSteps F (dratAddClauses (l.flatMap fun x ↦ clauses (f x).1 (f x).2)) := by
  induction l generalizing F with
  | nil => trivial
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.flatMap_cons, dratAddClauses_append]
    refine validDRATSteps_append
      (hvalid a List.mem_cons_self F (hF a List.mem_cons_self)) ?_
    rw [foldl_apply_dratAddClauses]
    refine ih hnd.2 (fun x hx ↦ hvalid x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ honly x (List.mem_cons_of_mem _ hx)) fun x hx c hc b hb ↦ ?_
    rcases List.mem_append.mp hc with hcF | hca
    · exact hF x (List.mem_cons_of_mem _ hx) c hcF b hb
    · have heq := honly a List.mem_cons_self c hca (.x k (f x).1 (f x).2, b) hb (le_refl k)
      simp only [PHPVar.x.injEq, true_and] at heq
      exact hnd.1 (List.mem_map.mpr ⟨x, hx, Prod.ext heq.1 heq.2⟩)

/-- Adding all full base-variable definitions `allBaseDefClausesFull k` to a formula `F` with all
variables at level `> k` is a valid DRAT step sequence. -/
theorem validDRATSteps_allBaseDefClausesFull {F : CNF PHPVar} {k : ℕ} (hF : AllVarsAbove F k) :
    ValidDRATSteps F (dratAddClauses (allBaseDefClausesFull k)) := by
  have hflat : allBaseDefClausesFull k =
      ((List.range k).flatMap fun h ↦ (List.range (k + 1)).map fun p ↦ (p, h)).flatMap
        fun ph ↦ baseDefClauses k ph.1 ph.2 := by
    simp [allBaseDefClausesFull, List.flatMap_assoc, List.flatMap_map]
  rw [hflat]
  refine validDRATSteps_flatMap_base k _ id (baseDefClauses k) ?_ ?_ ?_ ?_
  · rw [List.map_id]
    refine List.nodup_flatMap.mpr ⟨fun h _ ↦ ?_, ?_⟩
    · exact List.Nodup.map (fun _ _ heq ↦ (Prod.mk.inj heq).1) List.nodup_range
    · refine List.Pairwise.imp (fun hne x hx₁ hx₂ ↦ ?_) List.nodup_range
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, -, heq⟩ := List.mem_map.mp hx₂
      exact hne (Prod.mk.inj heq).2.symm
  · intro x hx G hG
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨h, hh, p, -, rfl⟩ := hx
    exact validDRATSteps_baseDefClauses hh hG
  · intro x _ c hc m hm hlev
    exact level_k_var_of_mem_baseDefClauses hc hm hlev
  · intro x _ c hcF b hb
    have hlt := hF c hcF (.x k x.1 x.2, b) hb
    simp [PHPVar.level] at hlt

/-- Adding all optimized base-variable definitions `allBaseDefClausesOpt k` to a formula `F` with
all variables at level `> k` is a valid DRAT step sequence. -/
theorem validDRATSteps_allBaseDefClausesOpt {F : CNF PHPVar} {k : ℕ} (hF : AllVarsAbove F k) :
    ValidDRATSteps F (dratAddClauses (allBaseDefClausesOpt k)) := by
  have hflat : allBaseDefClausesOpt k =
      ((List.range k).flatMap fun h ↦ (List.range (k + 1)).map fun p ↦ (p, h)).flatMap
        fun ph ↦ baseDefClausesOpt k ph.1 ph.2 := by
    simp [allBaseDefClausesOpt, List.flatMap_assoc, List.flatMap_map]
  rw [hflat]
  refine validDRATSteps_flatMap_base k _ id (baseDefClausesOpt k) ?_ ?_ ?_ ?_
  · rw [List.map_id]
    refine List.nodup_flatMap.mpr ⟨fun h _ ↦ ?_, ?_⟩
    · exact List.Nodup.map (fun _ _ heq ↦ (Prod.mk.inj heq).1) List.nodup_range
    · refine List.Pairwise.imp (fun hne x hx₁ hx₂ ↦ ?_) List.nodup_range
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, -, heq⟩ := List.mem_map.mp hx₂
      exact hne (Prod.mk.inj heq).2.symm
  · intro x hx G hG
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨h, hh, p, -, rfl⟩ := hx
    unfold baseDefClausesOpt
    split_ifs
    · exact validDRATSteps_baseDefClauses hh hG
    · exact validDRATSteps_baseDefClausesPos hG
  · intro x _ c hc m hm hlev
    exact level_k_var_of_mem_baseDefClausesOpt hc hm hlev
  · intro x _ c hcF b hb
    have hlt := hF c hcF (.x k x.1 x.2, b) hb
    simp [PHPVar.level] at hlt

/-- Exact count of full base-variable definition clauses: `4(k + 1)k` (`main.tex:785`). -/
theorem length_allBaseDefClausesFull (k : ℕ) :
    (allBaseDefClausesFull k).length = 4 * (k + 1) * k := by
  simp only [allBaseDefClausesFull, List.length_flatMap]
  have h1 : ∀ h : ℕ, ((List.range (k + 1)).map fun p ↦ (baseDefClauses k p h).length).sum =
      (k + 1) * 4 := by
    intro h
    have : ((List.range (k + 1)).map fun p ↦ (baseDefClauses k p h).length) =
        (List.range (k + 1)).map fun _ ↦ 4 := rfl
    rw [this, sum_map_const, List.length_range]
  have h2 : ((List.range k).map fun h ↦
      ((List.range (k + 1)).map fun p ↦ (baseDefClauses k p h).length).sum) =
      (List.range k).map fun _ ↦ (k + 1) * 4 :=
    List.map_congr_left fun h _ ↦ h1 h
  rw [h2, sum_map_const, List.length_range, Nat.mul_comm k ((k + 1) * 4), Nat.mul_comm (k + 1) 4]

/-- Exact count of optimized base-variable definition clauses: `(4k + 2)k` (`main.tex:725`). -/
theorem length_allBaseDefClausesOpt (k : ℕ) :
    (allBaseDefClausesOpt k).length = k * (4 * k + 2) := by
  simp only [allBaseDefClausesOpt, List.length_flatMap]
  have h1 : ∀ h : ℕ, ((List.range (k + 1)).map fun p ↦ (baseDefClausesOpt k p h).length).sum =
      4 * k + 2 := by
    intro h
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hlt : ((List.range k).map fun p ↦ (baseDefClausesOpt k p h).length) =
        (List.range k).map fun _ ↦ 4 := by
      refine List.map_congr_left fun p hp ↦ ?_
      simp [baseDefClausesOpt, List.mem_range.mp hp, baseDefClauses]
    rw [hlt, sum_map_const, List.length_range]
    simp [baseDefClausesOpt]
    omega
  have h2 : ((List.range k).map fun h ↦
      ((List.range (k + 1)).map fun p ↦ (baseDefClausesOpt k p h).length).sum) =
      (List.range k).map fun _ ↦ 4 * k + 2 :=
    List.map_congr_left fun h _ ↦ h1 h
  rw [h2, sum_map_const, List.length_range]

/-- Membership of `defPos1` and `defPos2` in `allBaseDefClausesOpt`. -/
theorem mem_allBaseDefClausesOpt_pos1 {k p h : ℕ} (hp : p ≤ k) (hh : h < k) :
    defPos1 k p h ∈ allBaseDefClausesOpt k := by
  refine List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
    List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp), ?_⟩⟩
  unfold baseDefClausesOpt
  split_ifs <;> simp [baseDefClauses]

theorem mem_allBaseDefClausesOpt_pos2 {k p h : ℕ} (hp : p ≤ k) (hh : h < k) :
    defPos2 k p h ∈ allBaseDefClausesOpt k := by
  refine List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
    List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp), ?_⟩⟩
  unfold baseDefClausesOpt
  split_ifs <;> simp [baseDefClauses]

theorem mem_allBaseDefClausesOpt_neg1 {k p h : ℕ} (hp : p < k) (hh : h < k) :
    defNeg1 k p h ∈ allBaseDefClausesOpt k := by
  refine List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
    List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩⟩
  simp [baseDefClausesOpt, hp, baseDefClauses]

theorem mem_allBaseDefClausesOpt_neg2 {k p h : ℕ} (hp : p < k) (hh : h < k) :
    defNeg2 k p h ∈ allBaseDefClausesOpt k := by
  refine List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
    List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩⟩
  simp [baseDefClausesOpt, hp, baseDefClauses]

theorem mem_allBaseDefClausesFull_of_mem {k p h : ℕ} (hp : p ≤ k) (hh : h < k)
    {c : Clause PHPVar} (hc : c ∈ baseDefClauses k p h) :
    c ∈ allBaseDefClausesFull k :=
  List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
    List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp), hc⟩⟩

/-- Membership of `defNeg1`, `defNeg2`, `defPos1`, `defPos2` in `allBaseDefClausesFull k`. -/
theorem mem_allBaseDefClausesFull_neg1 {k p h : ℕ} (hp : p ≤ k) (hh : h < k) :
    defNeg1 k p h ∈ allBaseDefClausesFull k :=
  mem_allBaseDefClausesFull_of_mem hp hh (by simp [baseDefClauses])

theorem mem_allBaseDefClausesFull_neg2 {k p h : ℕ} (hp : p ≤ k) (hh : h < k) :
    defNeg2 k p h ∈ allBaseDefClausesFull k :=
  mem_allBaseDefClausesFull_of_mem hp hh (by simp [baseDefClauses])

theorem mem_allBaseDefClausesFull_pos1 {k p h : ℕ} (hp : p ≤ k) (hh : h < k) :
    defPos1 k p h ∈ allBaseDefClausesFull k :=
  mem_allBaseDefClausesFull_of_mem hp hh (by simp [baseDefClauses])

theorem mem_allBaseDefClausesFull_pos2 {k p h : ℕ} (hp : p ≤ k) (hh : h < k) :
    defPos2 k p h ∈ allBaseDefClausesFull k :=
  mem_allBaseDefClausesFull_of_mem hp hh (by simp [baseDefClauses])

/-- Literals occurring in `defNeg1`, `defNeg2`, `defPos1`, `defPos2`. -/
theorem mem_defNeg1_iff {k p h : ℕ} {l : Literal PHPVar} :
    l ∈ defNeg1 k p h ↔
      l = (.x k p h, false) ∨ l = (.x (k + 1) p h, true) ∨ l = (.x (k + 1) p k, true) := by
  simp [defNeg1]

theorem mem_defNeg2_iff {k p h : ℕ} {l : Literal PHPVar} :
    l ∈ defNeg2 k p h ↔
      l = (.x k p h, false) ∨ l = (.x (k + 1) p h, true) ∨ l = (.x (k + 1) (k + 1) h, true) := by
  simp [defNeg2]

theorem mem_defPos1_iff {k p h : ℕ} {l : Literal PHPVar} :
    l ∈ defPos1 k p h ↔ l = (.x k p h, true) ∨ l = (.x (k + 1) p h, false) := by
  simp [defPos1]

theorem mem_defPos2_iff {k p h : ℕ} {l : Literal PHPVar} :
    l ∈ defPos2 k p h ↔
      l = (.x k p h, true) ∨ l = (.x (k + 1) p k, false) ∨ l = (.x (k + 1) (k + 1) h, false) := by
  simp [defPos2]

/-- Every clause of `allBaseDefClausesOpt k` containing `(.x k r h', true)` is `defPos1 k r h'`
or `defPos2 k r h'`. -/
theorem mem_allBaseDefClausesOpt_pos_occ {k r h' : ℕ} {c : Clause PHPVar}
    (hc : c ∈ allBaseDefClausesOpt k) (hpos : (.x k r h', true) ∈ c) :
    c = defPos1 k r h' ∨ c = defPos2 k r h' := by
  obtain ⟨h, -, p, -, hcp⟩ := by simpa [allBaseDefClausesOpt] using hc
  have h1 : c ∈ baseDefClauses k p h := by
    unfold baseDefClausesOpt at hcp
    split_ifs at hcp
    · exact hcp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcp
      simp [baseDefClauses, hcp]
  simp only [baseDefClauses, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl
  · simp [defNeg1] at hpos
  · simp [defNeg2] at hpos
  · simp only [defPos1, List.mem_cons, List.not_mem_nil, or_false] at hpos
    rcases hpos with h1 | h2
    · simp only [Prod.mk.injEq, PHPVar.x.injEq] at h1
      exact Or.inl (by rw [h1.1.2.1, h1.1.2.2])
    · simp at h2
  · simp only [defPos2, List.mem_cons, List.not_mem_nil, or_false] at hpos
    rcases hpos with h1 | h2 | h3
    · simp only [Prod.mk.injEq, PHPVar.x.injEq] at h1
      exact Or.inr (by rw [h1.1.2.1, h1.1.2.2])
    · simp at h2
    · simp at h3

private theorem mem_baseDefClauses_of_mem_baseDefClausesOpt {k p h : ℕ} {c : Clause PHPVar}
    (hc : c ∈ baseDefClausesOpt k p h) : c ∈ baseDefClauses k p h := by
  unfold baseDefClausesOpt at hc
  split_ifs at hc
  · exact hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    simp [baseDefClauses, hc]

/-- No clause of `allBaseDefClausesOpt k` contains any level-`k` `y`-literal. -/
theorem no_y_mem_allBaseDefClausesOpt {k g h : ℕ} {b : Bool} {c : Clause PHPVar}
    (hc : c ∈ allBaseDefClausesOpt k) : (.y k g h, b) ∉ c := by
  obtain ⟨h', -, p', -, hcp⟩ := by simpa [allBaseDefClausesOpt] using hc
  have hcp' := mem_baseDefClauses_of_mem_baseDefClausesOpt hcp
  simp only [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2,
    List.mem_cons, List.not_mem_nil, or_false] at hcp'
  rcases hcp' with rfl | rfl | rfl | rfl <;> simp

/-- A binary clause starting with `(.x k r h, false)` never belongs to `allBaseDefClausesOpt k`. -/
theorem pair_neg_notMem_allBaseDefClausesOpt {k r h : ℕ} (v : Literal PHPVar) :
    [(.x k r h, false), v] ∉ allBaseDefClausesOpt k := by
  intro hmem
  obtain ⟨h', -, p', -, hcp⟩ := by simpa [allBaseDefClausesOpt] using hmem
  have hcp' := mem_baseDefClauses_of_mem_baseDefClausesOpt hcp
  simp only [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2,
    List.mem_cons, List.not_mem_nil, or_false] at hcp'
  rcases hcp' with h' | h' | h' | h' <;> simp at h'

/-- Neither `[¬x(k, p, h), ¬x(k, q, h), +x(k+1, p, h)]` nor `[¬x(k, p, h), ¬x(k, q, h)]` belongs
to `allBaseDefClausesFull k`. -/
theorem cookPair_notMem_allBaseDefClausesFull {k p q h : ℕ} {c : Clause PHPVar}
    (hc : c = [(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)] ∨
          c = [(.x k p h, false), (.x k q h, false)]) :
    c ∉ allBaseDefClausesFull k := by
  intro hmem
  obtain ⟨h', -, p', -, hcb⟩ := by simpa [allBaseDefClausesFull] using hmem
  simp only [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2,
    List.mem_cons, List.not_mem_nil, or_false] at hcb
  rcases hc with rfl | rfl <;> rcases hcb with h' | h' | h' | h' <;> simp at h'

/-- The empty clause never belongs to `allBaseDefClausesOpt k`. -/
theorem nil_notMem_allBaseDefClausesOpt (k : ℕ) : [] ∉ allBaseDefClausesOpt k := by
  intro hmem
  obtain ⟨h', -, p', -, hcp⟩ := by simpa [allBaseDefClausesOpt] using hmem
  have hcp' := mem_baseDefClauses_of_mem_baseDefClausesOpt hcp
  simp [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2] at hcp'

/-- The empty clause never belongs to `allBaseDefClausesFull k`. -/
theorem nil_notMem_allBaseDefClausesFull (k : ℕ) : [] ∉ allBaseDefClausesFull k := by
  intro hmem
  obtain ⟨h', -, p', -, hcb⟩ := by simpa [allBaseDefClausesFull] using hmem
  simp [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2] at hcb

/-- For `k ≥ 1`, no level-`k` pigeon clause belongs to `allBaseDefClausesOpt k`. -/
theorem levelPigeonClause_notMem_allBaseDefClausesOpt {k p : ℕ} :
    levelPigeonClause k p ∉ allBaseDefClausesOpt k := by
  intro hmem
  obtain ⟨h', -, p', -, hcp⟩ := by simpa [allBaseDefClausesOpt] using hmem
  have hall_pos : ∀ l ∈ levelPigeonClause k p, l.2 = true := fun l hl ↦ by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hl; rfl
  have hcp' := mem_baseDefClauses_of_mem_baseDefClausesOpt hcp
  simp only [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2,
    List.mem_cons, List.not_mem_nil, or_false] at hcp'
  rcases hcp' with h1 | h2 | h3 | h4
  · have := hall_pos (.x k p' h', false) (h1 ▸ by simp); simp at this
  · have := hall_pos (.x k p' h', false) (h2 ▸ by simp); simp at this
  · have := hall_pos (.x (k + 1) p' h', false) (h3 ▸ by simp); simp at this
  · have := hall_pos (.x (k + 1) p' k, false) (h4 ▸ by simp); simp at this

/-- No level-`k` pigeon clause belongs to `allBaseDefClausesFull k`. -/
theorem levelPigeonClause_notMem_allBaseDefClausesFull {k p : ℕ} :
    levelPigeonClause k p ∉ allBaseDefClausesFull k := by
  intro hmem
  obtain ⟨h', -, p', -, hcb⟩ := by simpa [allBaseDefClausesFull] using hmem
  have hall_pos : ∀ l ∈ levelPigeonClause k p, l.2 = true := fun l hl ↦ by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hl; rfl
  simp only [baseDefClauses, defNeg1, defNeg2, defPos1, defPos2,
    List.mem_cons, List.not_mem_nil, or_false] at hcb
  rcases hcb with h1 | h2 | h3 | h4
  · have := hall_pos (.x k p' h', false) (h1 ▸ by simp); simp at this
  · have := hall_pos (.x k p' h', false) (h2 ▸ by simp); simp at this
  · have := hall_pos (.x (k + 1) p' h', false) (h3 ▸ by simp); simp at this
  · have := hall_pos (.x (k + 1) p' k, false) (h4 ▸ by simp); simp at this

/-- Every literal of `levelPigeonClause k p` is of the form `(.x k p h, true)` for `h < k`. -/
theorem mem_levelPigeonClause_iff {k p : ℕ} {l : Literal PHPVar} :
    l ∈ levelPigeonClause k p ↔ ∃ h < k, l = (.x k p h, true) := by
  simp only [levelPigeonClause, List.mem_map, List.mem_range]
  exact ⟨fun ⟨h, hh, heq⟩ ↦ ⟨h, hh, heq.symm⟩, fun ⟨h, hh, heq⟩ ↦ ⟨h, hh, heq.symm⟩⟩

@[simp] theorem length_levelPigeonClause (k p : ℕ) : (levelPigeonClause k p).length = k := by
  simp [levelPigeonClause]

private theorem allVarsGe_baseDefClauses (k p h : ℕ) :
    AllVarsGe (baseDefClauses k p h) k := by
  intro c hc l hl
  simp only [baseDefClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [defNeg1, defNeg2, defPos1, defPos2, List.mem_cons, List.not_mem_nil,
      or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;>
    simp [PHPVar.level]

theorem allVarsGe_allBaseDefClausesFull (k : ℕ) : AllVarsGe (allBaseDefClausesFull k) k := by
  intro c hc l hl
  obtain ⟨h, -, p, -, hc'⟩ := by simpa [allBaseDefClausesFull] using hc
  exact allVarsGe_baseDefClauses k p h c hc' l hl

theorem allVarsGe_allBaseDefClausesOpt (k : ℕ) : AllVarsGe (allBaseDefClausesOpt k) k := by
  intro c hc l hl
  obtain ⟨h, -, p, -, hc'⟩ := by simpa [allBaseDefClausesOpt] using hc
  unfold baseDefClausesOpt at hc'
  split_ifs at hc'
  · exact allVarsGe_baseDefClauses k p h c hc' l hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    exact allVarsGe_baseDefClauses k p h c (by simp [baseDefClauses, hc']) l hl

/-! ### Level-`k` AMO Unit-Propagation Invariant and Shared RUP Steps -/

/-- A formula `F` satisfies the level-`k` AMO unit-propagation property if, in any superformula `φ`
not deriving a conflict, forcing `+x(k, a, h)` in `φ.unitTrail` forces `¬x(k, b, h)` for every
other pigeon `b ≠ a` (`a, b ≤ k`, `h < k`). -/
@[expose] def HasLevelAMOProp (F : CNF PHPVar) (k : ℕ) : Prop :=
  ∀ (φ : CNF PHPVar), (∀ c ∈ F, c ∈ φ) → [] ∉ φ.unitPropagate →
    ∀ h < k, ∀ a ≤ k, ∀ b ≤ k, a ≠ b →
      (.x k a h, true) ∈ φ.unitTrail → (.x k b h, false) ∈ φ.unitTrail

/-- `HasLevelAMOProp` is monotone in the formula `F`. -/
theorem HasLevelAMOProp.mono {F G : CNF PHPVar} {k : ℕ}
    (hsub : ∀ c ∈ F, c ∈ G) (h : HasLevelAMOProp F k) : HasLevelAMOProp G k :=
  fun φ hG hno ↦ h φ (fun c hc ↦ hG c (hsub c hc)) hno

/-- The standard Pigeonhole Principle formula `phpCNF n` satisfies `HasLevelAMOProp (phpCNF n) n`.
-/
theorem hasLevelAMOProp_phpCNF (n : ℕ) : HasLevelAMOProp (phpCNF n) n := by
  intro φ hF hno h hh a ha b hb hab ha_trail
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hc : levelHoleClause n a b h ∈ φ :=
      hF _ (mem_phpCNF_levelHoleClause hlt hb hh)
    exact mem_unitTrail_of_pair_left hc ha_trail hno
  · have hc : levelHoleClause n b a h ∈ φ :=
      hF _ (mem_phpCNF_levelHoleClause hgt ha hh)
    exact mem_unitTrail_of_pair_right hc ha_trail hno

/-- Shared Phase-4 RUP lemma (Section 4.4, `main.tex:666-706`): given `HasLevelAMOProp F (k + 1)`,
level-`(k + 1)` pigeon clauses, and level-`k` `defPos1`/`defPos2` clauses, the new pigeon clause
`levelPigeonClause k p` (`p ≤ k`) is implied by unit propagation (`IsRUP`). -/
theorem isRUP_levelPigeonClause {F : CNF PHPVar} {k p : ℕ} (hp : p ≤ k)
    (hamo : HasLevelAMOProp F (k + 1))
    (hpig : ∀ q ≤ k + 1, levelPigeonClause (k + 1) q ∈ F)
    (hpos1 : ∀ h < k, defPos1 k p h ∈ F)
    (hpos2 : ∀ h < k, defPos2 k p h ∈ F) :
    IsRUP F (levelPigeonClause k p) := by
  refine unitImplies_of_contradiction fun φ hFφ htrail hno ↦ ?_
  have hneg_x' : ∀ h < k, (.x k p h, false) ∈ φ.unitTrail := fun h hh ↦
    htrail (.x k p h, true) (List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩)
  -- Step 1: from `defPos1 k p h` and `¬x'_{ph}`, force `¬x_{ph}` for all `h < k`.
  have hneg_xp : ∀ h < k, (.x (k + 1) p h, false) ∈ φ.unitTrail := fun h hh ↦
    mem_unitTrail_of_pair_left (hFφ _ (hpos1 h hh)) (hneg_x' h hh) hno
  -- Step 2: from `levelPigeonClause (k + 1) p`, force `+x_{p, k}`.
  have hpos_xpk : (.x (k + 1) p k, true) ∈ φ.unitTrail := by
    refine mem_unitTrail_of_clause_nodup (hFφ _ (hpig p (by omega)))
      (levelPigeonClause_nodup (k + 1) p) (fun m hm hne ↦ ?_) hno
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    have hlt : h < k + 1 := List.mem_range.mp hh
    have hhk : h ≠ k := fun heq ↦ hne (heq ▸ rfl)
    exact hneg_xp h (by omega)
  -- Step 3: from `defPos2 k p h`, `¬x'_{ph}`, and `+x_{p, k}`, force `¬x_{k+1, h}` for `h < k`.
  have hneg_xk1 : ∀ h < k, (.x (k + 1) (k + 1) h, false) ∈ φ.unitTrail := fun h hh ↦
    mem_unitTrail_of_triple_third (hFφ _ (hpos2 h hh)) (defPos2_nodup hp)
      (hneg_x' h hh) hpos_xpk hno
  -- Step 4: from `levelPigeonClause (k + 1) (k + 1)`, force `+x_{k+1, k}`.
  have hpos_xk1k : (.x (k + 1) (k + 1) k, true) ∈ φ.unitTrail := by
    refine mem_unitTrail_of_clause_nodup (hFφ _ (hpig (k + 1) le_rfl))
      (levelPigeonClause_nodup (k + 1) (k + 1)) (fun m hm hne ↦ ?_) hno
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    have hlt : h < k + 1 := List.mem_range.mp hh
    have hhk : h ≠ k := fun heq ↦ hne (heq ▸ rfl)
    exact hneg_xk1 h (by omega)
  -- Step 5: level-(k+1) AMO on hole `k` derives `¬x_{k+1, k}` from `+x_{p, k}`, contradiction.
  have hneg_xk1k : (.x (k + 1) (k + 1) k, false) ∈ φ.unitTrail :=
    hamo φ hFφ hno k (Nat.lt_succ_self k) p (by omega) (k + 1) le_rfl (by omega) hpos_xpk
  exact unitTrail_contradiction hpos_xk1k hneg_xk1k

/-- All `k + 1` pigeon clauses at level `k`. -/
@[expose] def allLevelPigeonClauses (k : ℕ) : CNF PHPVar :=
  (List.range (k + 1)).map (levelPigeonClause k)

@[simp] theorem length_allLevelPigeonClauses (k : ℕ) :
    (allLevelPigeonClauses k).length = k + 1 := by
  simp [allLevelPigeonClauses]

theorem mem_allLevelPigeonClauses {k p : ℕ} (hp : p ≤ k) :
    levelPigeonClause k p ∈ allLevelPigeonClauses k :=
  List.mem_map.mpr ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le hp), rfl⟩

theorem allVarsGe_allLevelPigeonClauses (k : ℕ) : AllVarsGe (allLevelPigeonClauses k) k := by
  intro c hc l hl
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hl
  exact le_refl k

/-- Adding all `k + 1` pigeon clauses at level `k ≥ 1` is a valid DRAT sequence of RUP steps,
provided none of them already belong to `F`. -/
theorem validDRATSteps_allLevelPigeonClauses {F : CNF PHPVar} {k : ℕ} (hk : 1 ≤ k)
    (hamo : HasLevelAMOProp F (k + 1))
    (hpig : ∀ q ≤ k + 1, levelPigeonClause (k + 1) q ∈ F)
    (hpos1 : ∀ p ≤ k, ∀ h < k, defPos1 k p h ∈ F)
    (hpos2 : ∀ p ≤ k, ∀ h < k, defPos2 k p h ∈ F)
    (hfresh : ∀ p ≤ k, levelPigeonClause k p ∉ F) :
    ValidDRATSteps F (dratAddClauses (allLevelPigeonClauses k)) := by
  have hgen : ∀ (ps : List ℕ) (G : CNF PHPVar), ps.Nodup →
      (∀ p ∈ ps, p ≤ k) →
      (∀ c ∈ F, c ∈ G) →
      (∀ p ∈ ps, levelPigeonClause k p ∉ G) →
      ValidDRATSteps G (dratAddClauses (ps.map (levelPigeonClause k))) := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _ _; trivial
    | cons p ps ih =>
      intro G hnd hle hsub hnotG
      rw [List.nodup_cons] at hnd
      have hp : p ≤ k := hle p List.mem_cons_self
      have hrup : IsRUP G (levelPigeonClause k p) :=
        isRUP_levelPigeonClause hp (hamo.mono hsub)
          (fun q hq ↦ hsub _ (hpig q hq))
          (fun h hh ↦ hsub _ (hpos1 p hp h hh))
          (fun h hh ↦ hsub _ (hpos2 p hp h hh))
      refine ⟨⟨hnotG p List.mem_cons_self, Or.inl hrup⟩, ?_⟩
      refine ih (G ++ [levelPigeonClause k p]) hnd.2
        (fun q hq ↦ hle q (List.mem_cons_of_mem _ hq))
        (fun c hc ↦ List.mem_append_left _ (hsub c hc))
        fun q hq hmem ↦ ?_
      rcases List.mem_append.mp hmem with hG | hsing
      · exact hnotG q (List.mem_cons_of_mem _ hq) hG
      · have heq := List.mem_singleton.mp hsing
        have hmem0 : (.x k q 0, true) ∈ levelPigeonClause k q :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩
        rw [heq] at hmem0
        obtain ⟨h, -, hlit⟩ := List.mem_map.mp hmem0
        simp only [Prod.mk.injEq, PHPVar.x.injEq] at hlit
        exact hnd.1 (hlit.1.2.1 ▸ hq)
  exact hgen (List.range (k + 1)) F List.nodup_range
    (fun p hp ↦ Nat.le_of_lt_succ (List.mem_range.mp hp))
    (fun _ hc ↦ hc) (fun p hp ↦ hfresh p (Nat.le_of_lt_succ (List.mem_range.mp hp)))

/-- Final empty-clause RUP derivation from level-1 pigeon clauses and level-1 AMO. -/
theorem isRUP_nil_of_level1 {F : CNF PHPVar}
    (hamo : HasLevelAMOProp F 1)
    (hp0 : levelPigeonClause 1 0 ∈ F)
    (hp1 : levelPigeonClause 1 1 ∈ F) :
    IsRUP F [] := by
  refine unitImplies_of_contradiction fun φ hFφ _ hno ↦ ?_
  have hx0 : (.x 1 0 0, true) ∈ φ.unitTrail :=
    mem_unitTrail_of_mem_singleton (hFφ _ hp0) hno
  have hx1 : (.x 1 1 0, true) ∈ φ.unitTrail :=
    mem_unitTrail_of_mem_singleton (hFφ _ hp1) hno
  have hneg1 : (.x 1 1 0, false) ∈ φ.unitTrail :=
    hamo φ hFφ hno 0 (by omega) 0 (by omega) 1 (by omega) (by omega) hx0
  exact unitTrail_contradiction hx1 hneg1

end Papers.arxiv_2207_11284
