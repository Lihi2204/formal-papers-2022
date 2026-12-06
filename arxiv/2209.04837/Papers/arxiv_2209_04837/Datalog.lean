module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.Syntax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# DATALOG, Revised DATALOG, and Proposition 2

This module formalizes Definitions 2–3 and Proposition 2 of Section 3 of Feng and Zhao
(`arXiv:2209.04837`):

* **Definitions 2 & 3**: `DATALOG`, `DATALOG*`, `DATALOG^r`, and `DATALOG^{*r}` programs and
  formulas, with simultaneous stage semantics `stage k` and least fixed-point semantics `lfp`.
* **Proposition 2 (`pro:FOeqToBndD^r`)**: every first-order formula is equivalent to a bounded
  `DATALOG^r` formula.

## Main definitions

* `Papers.arxiv_2209_04837.DatalogRule`, `Papers.arxiv_2209_04837.DatalogProgram`,
  `Papers.arxiv_2209_04837.DatalogFormula`: Datalog programs and formulas with syntactic
  fragments `IsDatalog`, `IsDatalogStar`, `IsDatalogR`, `IsDatalogStarR`.
* `Papers.arxiv_2209_04837.DatalogFormula.IsBounded`: boundedness of a Datalog formula.

## Main results

* `Papers.arxiv_2209_04837.DatalogProgram.stage_eq_lfp_of_finite`: finite-domain convergence.
* `Papers.arxiv_2209_04837.prop2_fo_equiv_bounded_datalogR`: Proposition 2.

## References

* S. Feng and X. Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*,
  Studies in Logic 5 (2012), 11–34, `arXiv:2209.04837`, Section 3.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure

universe u v w

/-! ### Definitions 2 & 3: `DATALOG`, `DATALOG*`, `DATALOG^r`, `DATALOG^{*r}` -/

/-- A rule `head ← body, lits, foGuards` of a Datalog (or extended Datalog) program over
extensional language `L` and intensional relation symbols `V` of arities `arity`. -/
structure DatalogRule (L : Language.{u, v}) {V : Type} (arity : V → ℕ) : Type (max u v) where
  /-- Number of variables occurring in the rule. -/
  width : ℕ
  /-- Head intensional atom `R(t̄)`. -/
  head : RelAtom L arity (Fin width)
  /-- Positive intensional body atoms (`R(x̄)` or `∀ ȳ, R(ȳ, z̄)`). -/
  body : List (RevisedAtom L arity (Fin width))
  /-- Extensional literal guards (`P(ȳ)` or `¬ P(ȳ)`, including equality/inequality). -/
  lits : List (Literal L (Fin width))
  /-- Extensional first-order formula guards (used in `DATALOG*` and `DATALOG^{*r}`). -/
  foGuards : List (L.Formula (Fin width))

namespace DatalogRule

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ}

/-- All intensional body atoms are ordinary atomic formulas (`bound = 0`). -/
@[expose]
def IsAtomicBody (r : DatalogRule L arity) : Prop :=
  ∀ α ∈ r.body, α.IsAtomic

/-- No non-literal first-order guards occur in the rule body. -/
@[expose]
def HasOnlyLiteralGuards (r : DatalogRule L arity) : Prop :=
  r.foGuards = []

theorem hasOnlyLiteralGuards_def (r : DatalogRule L arity) :
    r.HasOnlyLiteralGuards ↔ r.foGuards = [] := by rfl

/-- Whether the body of `r` is satisfied under extensional `M`, intensional relations `R`, and
variable assignment `v`. -/
@[expose]
def BodyHolds {M : Type w} [L.Structure M] (r : DatalogRule L arity)
    (R : RelInterp arity M) (v : Fin r.width → M) : Prop :=
  (∀ α ∈ r.body, α.Holds R v) ∧
  (∀ l ∈ r.lits, l.Realize v) ∧
  (∀ φ ∈ r.foGuards, φ.Realize v)

theorem bodyHolds_def {M : Type w} [L.Structure M] (r : DatalogRule L arity)
    (R : RelInterp arity M) (v : Fin r.width → M) :
    r.BodyHolds R v ↔
      (∀ α ∈ r.body, α.Holds R v) ∧
      (∀ l ∈ r.lits, l.Realize v) ∧
      (∀ φ ∈ r.foGuards, φ.Realize v) := by rfl

theorem BodyHolds.mono {M : Type w} [L.Structure M] {r : DatalogRule L arity}
    {R S : RelInterp arity M} (hRS : R ≤ S) {v : Fin r.width → M} (h : r.BodyHolds R v) :
    r.BodyHolds S v :=
  ⟨fun α hα => (h.1 α hα).mono hRS, h.2.1, h.2.2⟩

end DatalogRule

/-- A Datalog (or extended Datalog) program over extensional language `L` (Definitions 2 & 3). -/
structure DatalogProgram (L : Language.{u, v}) : Type (max u v) where
  /-- Number of intensional (IDB) relation symbols. -/
  numIDB : ℕ
  /-- Arity of each IDB relation symbol (0-ary allowed). -/
  arity : Fin numIDB → ℕ
  /-- Finite list of rules. -/
  rules : List (DatalogRule L arity)

namespace DatalogProgram

variable {L : Language.{u, v}}

/-- `DATALOG` program (Definition 2). -/
@[expose]
def IsDatalog (P : DatalogProgram L) : Prop :=
  ∀ r ∈ P.rules, r.IsAtomicBody ∧ r.HasOnlyLiteralGuards

/-- `DATALOG*` program (Definition 3, bullet 1). -/
@[expose]
def IsDatalogStar (P : DatalogProgram L) : Prop :=
  ∀ r ∈ P.rules, r.IsAtomicBody

/-- `DATALOG^r` program (Definition 3, bullet 2). -/
@[expose]
def IsDatalogR (P : DatalogProgram L) : Prop :=
  ∀ r ∈ P.rules, r.HasOnlyLiteralGuards

theorem isDatalogR_def (P : DatalogProgram L) :
    P.IsDatalogR ↔ ∀ r ∈ P.rules, r.HasOnlyLiteralGuards := by rfl

/-- `DATALOG^{*r}` program (Definition 3, bullet 3): arbitrary revised bodies and first-order
guards. -/
@[expose]
def IsDatalogStarR (P : DatalogProgram L) : Prop :=
  ∀ r ∈ P.rules, (∀ α ∈ r.body, α = α) ∧ (∀ φ ∈ r.foGuards, φ = φ)

theorem IsDatalog.isDatalogStar {P : DatalogProgram L} (h : P.IsDatalog) : P.IsDatalogStar :=
  fun r hr => (h r hr).1

theorem IsDatalog.isDatalogR {P : DatalogProgram L} (h : P.IsDatalog) : P.IsDatalogR :=
  fun r hr => (h r hr).2

/-- The immediate-consequence operator `T_Π` on intensional relations over `M`. -/
@[expose]
def step (P : DatalogProgram L) (M : Type w) [L.Structure M] :
    RelInterp P.arity M →o RelInterp P.arity M where
  toFun R i := {t | ∃ r ∈ P.rules, ∃ v : Fin r.width → M, r.BodyHolds R v ∧
    (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ : Σ k, Fin (P.arity k) → M) = ⟨i, t⟩}
  monotone' R S hRS i := by
    rintro t ⟨r, hr, v, hbody, hhead⟩
    exact ⟨r, hr, v, hbody.mono hRS, hhead⟩

@[simp]
theorem mem_step_iff (P : DatalogProgram L) (M : Type w) [L.Structure M]
    (R : RelInterp P.arity M) (i : Fin P.numIDB) (t : Fin (P.arity i) → M) :
    t ∈ P.step M R i ↔
      ∃ r ∈ P.rules, ∃ v : Fin r.width → M, r.BodyHolds R v ∧
        (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ :
          Σ k, Fin (P.arity k) → M) = ⟨i, t⟩ := by rfl

theorem step_apply (P : DatalogProgram L) (M : Type w) [L.Structure M]
    (R : RelInterp P.arity M) (i : Fin P.numIDB) :
    P.step M R i =
      {t | ∃ r ∈ P.rules, ∃ v : Fin r.width → M, r.BodyHolds R v ∧
        (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ :
          Σ k, Fin (P.arity k) → M) = ⟨i, t⟩} :=
  rfl

/-- The `k`-th stage `R_{(k)} = T_Π^k(∅)` of simultaneous evaluation. -/
@[expose]
def stage (P : DatalogProgram L) (M : Type w) [L.Structure M] (k : ℕ) : RelInterp P.arity M :=
  (P.step M)^[k] ⊥

/-- The least fixed point `R_{(∞)} = lfp(T_Π)`. -/
@[expose]
def lfp (P : DatalogProgram L) (M : Type w) [L.Structure M] : RelInterp P.arity M :=
  (P.step M).lfp

theorem lfp_def (P : DatalogProgram L) (M : Type w) [L.Structure M] :
    P.lfp M = (P.step M).lfp := rfl

theorem stage_zero (P : DatalogProgram L) (M : Type w) [L.Structure M] :
    P.stage M 0 = ⊥ := rfl

theorem stage_succ (P : DatalogProgram L) (M : Type w) [L.Structure M] (k : ℕ) :
    P.stage M (k + 1) = P.step M (P.stage M k) := by
  exact Function.iterate_succ_apply' (P.step M) k ⊥

theorem stage_mono (P : DatalogProgram L) (M : Type w) [L.Structure M] :
    Monotone (P.stage M) := by
  have hstep : ∀ k, P.stage M k ≤ P.stage M (k + 1) := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      rw [stage_succ, stage_succ]
      exact (P.step M).monotone ih
  exact monotone_nat_of_le_succ hstep

theorem stage_le_lfp (P : DatalogProgram L) (M : Type w) [L.Structure M] (k : ℕ) :
    P.stage M k ≤ P.lfp M := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [stage_succ, lfp, ← (P.step M).map_lfp]
    exact (P.step M).monotone ih

/-- On any finite structure, the stage chain stabilizes at `lfp` in at most
`∑ i, |M|^(arity i)` steps. -/
theorem stage_eq_lfp_of_finite (P : DatalogProgram L) (M : Type w) [L.Structure M] [Finite M] :
    ∃ N : ℕ, P.stage M N = P.lfp M := by
  classical
  let _ := Fintype.ofFinite M
  let bound : ℕ := ∑ i : Fin P.numIDB, Fintype.card (Fin (P.arity i) → M)
  let count (R : RelInterp P.arity M) : ℕ :=
    ∑ i : Fin P.numIDB, (Finset.univ.filter (fun t : Fin (P.arity i) → M => t ∈ R i)).card
  have hle_bound : ∀ R : RelInterp P.arity M, count R ≤ bound := fun R =>
    Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _
  have hstrict : ∀ {R S : RelInterp P.arity M}, R < S → count R < count S := by
    intro R S hRS
    have hle : R ≤ S := hRS.le
    have hne : R ≠ S := hRS.ne
    have hex : ∃ i, ∃ t, t ∈ S i ∧ t ∉ R i := by
      by_contra hall
      push Not at hall
      apply hne
      funext i; ext t
      exact ⟨fun h => hle i h, fun h => hall i t h⟩
    obtain ⟨i₀, t₀, htS, htR⟩ := hex
    refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hle i ht)) ⟨i₀, Finset.mem_univ _, Finset.card_lt_card ?_⟩
    rw [Finset.ssubset_iff_of_subset (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hle i₀ ht)]
    exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS⟩, by simp [htR]⟩
  have hex_eq : ∃ k ≤ bound, P.stage M k = P.stage M (k + 1) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ k ≤ bound + 1, k ≤ count (P.stage M k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : P.stage M k < P.stage M (k + 1) :=
          lt_of_le_of_ne (P.stage_mono M (Nat.le_add_right k 1)) (hall k (by omega))
        have hc := hstrict hlt
        have := ih (by omega)
        omega
    have := hgrow (bound + 1) le_rfl
    have := hle_bound (P.stage M (bound + 1))
    omega
  obtain ⟨k, _, hk⟩ := hex_eq
  refine ⟨k, le_antisymm (P.stage_le_lfp M k) ?_⟩
  exact (P.step M).lfp_le (by rw [← stage_succ, ← hk])

/-- On any finite structure, `lfp` equals the countable union `⋃ k, stage k` (matching
`R_{(∞)} = ⋃_{n ≥ 0} R_{(n)}` in `revisedhorn.tex:549`). -/
theorem mem_lfp_iff_exists_stage (P : DatalogProgram L) (M : Type w) [L.Structure M] [Finite M]
    (i : Fin P.numIDB) (t : Fin (P.arity i) → M) :
    t ∈ P.lfp M i ↔ ∃ k : ℕ, t ∈ P.stage M k i := by
  constructor
  · intro ht
    obtain ⟨N, hN⟩ := P.stage_eq_lfp_of_finite M
    exact ⟨N, hN.symm ▸ ht⟩
  · rintro ⟨k, hk⟩
    exact P.stage_le_lfp M k i hk

/-- On structures of cardinality at most `1`, `stage Π.numIDB = lfp`. -/
theorem stage_numIDB_eq_lfp_of_subsingleton (P : DatalogProgram L) (M : Type w) [L.Structure M]
    [Subsingleton M] : P.stage M P.numIDB = P.lfp M := by
  classical
  have _ : Finite M := Finite.of_subsingleton
  let _ := Fintype.ofFinite M
  have hcard : ∀ i : Fin P.numIDB, Fintype.card (Fin (P.arity i) → M) ≤ 1 := by
    intro i
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  let count (R : RelInterp P.arity M) : ℕ :=
    ∑ i : Fin P.numIDB, (Finset.univ.filter (fun t : Fin (P.arity i) → M => t ∈ R i)).card
  have hle_n : ∀ R : RelInterp P.arity M, count R ≤ P.numIDB := fun R => by
    calc count R ≤ ∑ i : Fin P.numIDB, Fintype.card (Fin (P.arity i) → M) :=
          Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _
      _ ≤ ∑ _i : Fin P.numIDB, 1 := Finset.sum_le_sum fun i _ => hcard i
      _ = P.numIDB := by simp
  have hstrict : ∀ {R S : RelInterp P.arity M}, R < S → count R < count S := by
    intro R S hRS
    have hle := hRS.le
    have hex : ∃ i, ∃ t, t ∈ S i ∧ t ∉ R i := by
      by_contra hall; push Not at hall
      exact hRS.ne (funext fun i => Set.ext fun t => ⟨fun h => hle i h,
        fun h => hall i t h⟩)
    obtain ⟨i₀, t₀, htS, htR⟩ := hex
    refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hle i ht)) ⟨i₀, Finset.mem_univ _, Finset.card_lt_card ?_⟩
    rw [Finset.ssubset_iff_of_subset (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hle i₀ ht)]
    exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS⟩, by simp [htR]⟩
  have hex_eq : ∃ k ≤ P.numIDB, P.stage M k = P.stage M (k + 1) := by
    by_contra hall; push Not at hall
    have hgrow : ∀ k ≤ P.numIDB + 1, k ≤ count (P.stage M k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt := lt_of_le_of_ne (P.stage_mono M (Nat.le_add_right k 1)) (hall k (by omega))
        have := hstrict hlt; have := ih (by omega); omega
    have := hgrow (P.numIDB + 1) le_rfl
    have := hle_n (P.stage M (P.numIDB + 1))
    omega
  obtain ⟨k, hk_le, hk⟩ := hex_eq
  have hlfp_k : P.stage M k = P.lfp M :=
    le_antisymm (P.stage_le_lfp M k) ((P.step M).lfp_le (by rw [← stage_succ, ← hk]))
  exact le_antisymm (P.stage_le_lfp M P.numIDB) (hlfp_k ▸ P.stage_mono M hk_le)

end DatalogProgram

/-- A Datalog formula `(Π, P)` of arity `free` (`revisedhorn.tex:556-570`). -/
structure DatalogFormula (L : Language.{u, v}) (free : ℕ) : Type (max u v) where
  /-- The underlying Datalog program. -/
  prog : DatalogProgram L
  /-- The designated intensional target predicate `P`. -/
  target : Fin prog.numIDB
  /-- The arity of `P` matches `free`. -/
  arity_target : prog.arity target = free

namespace DatalogFormula

variable {L : Language.{u, v}} {free : ℕ}

/-- Fixed-point semantics `M ⊨ (Π, P)[a]`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] (F : DatalogFormula L free) (a : Fin free → M) : Prop :=
  a ∘ Fin.cast F.arity_target ∈ F.prog.lfp M F.target

theorem realize_def {M : Type w} [L.Structure M] (F : DatalogFormula L free)
    (a : Fin free → M) :
    F.Realize a ↔ a ∘ Fin.cast F.arity_target ∈ F.prog.lfp M F.target := by rfl

/-- Stage-`k` semantics `a ∈ P_{(k)}`. -/
@[expose]
def StageRealize {M : Type w} [L.Structure M] (F : DatalogFormula L free) (k : ℕ)
    (a : Fin free → M) : Prop :=
  a ∘ Fin.cast F.arity_target ∈ F.prog.stage M k F.target

theorem stageRealize_def {M : Type w} [L.Structure M] (F : DatalogFormula L free) (k : ℕ)
    (a : Fin free → M) :
    F.StageRealize k a ↔ a ∘ Fin.cast F.arity_target ∈ F.prog.stage M k F.target := by rfl

/-- A Datalog formula is **bounded** (`revisedhorn.tex:630-633`) if there is a uniform stage `k`
such that `P_{(k)} = P_{(∞)}` on all finite structures. -/
@[expose]
def IsBounded.{w', u', v'} {L : Language.{u', v'}} {free : ℕ}
    (F : DatalogFormula L free) : Prop :=
  ∃ k : ℕ, ∀ (M : Type w') [L.Structure M] [Finite M] (a : Fin free → M),
    F.StageRealize k a ↔ F.Realize a

end DatalogFormula

/-! ### Program merging and modular composition helpers -/

section ProgramOps

variable {L : Language.{u, v}}

/-- Reindex a Datalog rule along an arity-preserving map `f : Fin n₁ → Fin n₂`. -/
abbrev DatalogRule.mapRel {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (r : DatalogRule L ar₁) :
    DatalogRule L ar₂ where
  width := r.width
  head := ⟨f r.head.rel, fun j => r.head.args (Fin.cast (hf r.head.rel) j)⟩
  body := r.body.map fun α =>
    ⟨α.bound, f α.rel, fun j => α.args (Fin.cast (hf α.rel) j)⟩
  lits := r.lits
  foGuards := r.foGuards

theorem DatalogRule.mapRel_width {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (r : DatalogRule L ar₁) :
    (r.mapRel f hf).width = r.width := rfl

theorem DatalogRule.mapRel_head {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (r : DatalogRule L ar₁) :
    (r.mapRel f hf).head =
      ⟨f r.head.rel, fun j => r.head.args (Fin.cast (hf r.head.rel) j)⟩ := rfl

theorem DatalogRule.mapRel_body {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (r : DatalogRule L ar₁) :
    (r.mapRel f hf).body = r.body.map fun α =>
      ⟨α.bound, f α.rel, fun j => α.args (Fin.cast (hf α.rel) j)⟩ := rfl

theorem DatalogRule.mapRel_lits {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (r : DatalogRule L ar₁) :
    (r.mapRel f hf).lits = r.lits := rfl

theorem DatalogRule.mapRel_foGuards {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (r : DatalogRule L ar₁) :
    (r.mapRel f hf).foGuards = r.foGuards := rfl

theorem DatalogRule.bodyHolds_mapRel {M : Type w} [L.Structure M]
    {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (f : Fin n₁ → Fin n₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (r : DatalogRule L ar₁) (R : RelInterp ar₂ M) (v : Fin r.width → M) :
    (r.mapRel f hf).BodyHolds R v ↔
      r.BodyHolds (fun i => {t | t ∘ Fin.cast (hf i) ∈ R (f i)}) v := by
  rw [DatalogRule.bodyHolds_def, r.bodyHolds_def]; dsimp only [DatalogRule.mapRel]
  refine and_congr ?_ Iff.rfl
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun _ _ => Iff.rfl

theorem DatalogRule.head_mapRel_iff {M : Type w} [L.Structure M]
    {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    {f : Fin n₁ → Fin n₂} (hf_inj : Function.Injective f) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (r : DatalogRule L ar₁) (v : Fin r.width → M)
    (i : Fin n₁) (t : Fin (ar₂ (f i)) → M) :
    (⟨(r.mapRel f hf).head.rel, fun j => ((r.mapRel f hf).head.args j).realize v⟩ :
      Σ k, Fin (ar₂ k) → M) = ⟨f i, t⟩ ↔
    (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ : Σ k, Fin (ar₁ k) → M) =
      ⟨i, t ∘ Fin.cast (hf i).symm⟩ := by
  constructor
  · intro h
    have hrel : r.head.rel = i := hf_inj (congrArg Sigma.fst h)
    subst hrel
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) (Fin.cast (hf r.head.rel).symm j)
    simpa [DatalogRule.mapRel] using h2
  · intro h
    have hrel : r.head.rel = i := (Sigma.ext_iff.mp h).1
    subst hrel
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) (Fin.cast (hf r.head.rel) j)
    simpa [DatalogRule.mapRel, Fin.cast_cast] using h2

/-- Combine two Datalog programs on disjoint IDB namespaces `Fin n₁` and `Fin n₂` into one program
on `Fin (n₁ + n₂)`. -/
abbrev DatalogProgram.union (P₁ P₂ : DatalogProgram L) : DatalogProgram L where
  numIDB := P₁.numIDB + P₂.numIDB
  arity := Fin.append P₁.arity P₂.arity
  rules :=
    P₁.rules.map (DatalogRule.mapRel (Fin.castAdd P₂.numIDB) (fun i => by simp)) ++
    P₂.rules.map (DatalogRule.mapRel (Fin.natAdd P₁.numIDB) (fun i => by simp))

theorem DatalogProgram.stage_union {M : Type w} [L.Structure M]
    (P₁ P₂ : DatalogProgram L) (k : ℕ) :
    (P₁.union P₂).stage M k = fun i =>
      Fin.addCases (motive := fun j => Set (Fin (Fin.append P₁.arity P₂.arity j) → M))
        (fun i₁ => {t | t ∘ Fin.cast (by simp) ∈ P₁.stage M k i₁})
        (fun i₂ => {t | t ∘ Fin.cast (by simp) ∈ P₂.stage M k i₂}) i := by
  induction k with
  | zero =>
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      · ext t; simp [DatalogProgram.stage_zero, Pi.bot_apply]
  | succ k ih =>
    have hR₁ : (fun j : Fin P₁.numIDB =>
        {s | s ∘ Fin.cast (by simp) ∈ (P₁.union P₂).stage M k (Fin.castAdd P₂.numIDB j)}) =
        P₁.stage M k := by
      funext j; rw [ih]; ext s; simp [Function.comp_def]
    have hR₂ : (fun j : Fin P₂.numIDB =>
        {s | s ∘ Fin.cast (by simp) ∈ (P₁.union P₂).stage M k (Fin.natAdd P₁.numIDB j)}) =
        P₂.stage M k := by
      funext j; rw [ih]; ext s; simp [Function.comp_def]
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · ext t
      simp only [Fin.addCases_left, Set.mem_ofPred_eq, DatalogProgram.stage_succ,
        DatalogProgram.mem_step_iff]
      constructor
      · rintro ⟨r', hr', v, hbody, hhead⟩
        simp only [DatalogProgram.union, List.mem_append, List.mem_map] at hr'
        rcases hr' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · rw [DatalogRule.bodyHolds_mapRel, hR₁] at hbody
          rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)] at hhead
          exact ⟨r, hr, v, hbody, hhead⟩
        · have hval := congrArg Fin.val (congrArg Sigma.fst hhead)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
      · rintro ⟨r, hr, v, hbody, hhead⟩
        refine ⟨r.mapRel (Fin.castAdd P₂.numIDB) (fun j => by simp), ?_, v, ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
        · rw [DatalogRule.bodyHolds_mapRel, hR₁]; exact hbody
        · rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)]
          exact hhead
    · ext t
      simp only [Fin.addCases_right, Set.mem_ofPred_eq, DatalogProgram.stage_succ,
        DatalogProgram.mem_step_iff]
      constructor
      · rintro ⟨r', hr', v, hbody, hhead⟩
        simp only [DatalogProgram.union, List.mem_append, List.mem_map] at hr'
        rcases hr' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · have hval := congrArg Fin.val (congrArg Sigma.fst hhead)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        · rw [DatalogRule.bodyHolds_mapRel, hR₂] at hbody
          rw [DatalogRule.head_mapRel_iff (Fin.natAdd_injective _ _)] at hhead
          exact ⟨r, hr, v, hbody, hhead⟩
      · rintro ⟨r, hr, v, hbody, hhead⟩
        refine ⟨r.mapRel (Fin.natAdd P₁.numIDB) (fun j => by simp), ?_, v, ?_, ?_⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
        · rw [DatalogRule.bodyHolds_mapRel, hR₂]; exact hbody
        · rw [DatalogRule.head_mapRel_iff (Fin.natAdd_injective _ _)]
          exact hhead

theorem DatalogProgram.lfp_union {M : Type w} [L.Structure M]
    (P₁ P₂ : DatalogProgram L) :
    (∀ i₁, (P₁.union P₂).lfp M (Fin.castAdd P₂.numIDB i₁) =
      {t | t ∘ Fin.cast (by simp) ∈ P₁.lfp M i₁}) ∧
    (∀ i₂, (P₁.union P₂).lfp M (Fin.natAdd P₁.numIDB i₂) =
      {t | t ∘ Fin.cast (by simp) ∈ P₂.lfp M i₂}) := by
  let Rcomb : RelInterp (P₁.union P₂).arity M := fun j =>
    Fin.addCases (motive := fun k => Set (Fin (Fin.append P₁.arity P₂.arity k) → M))
      (fun i₁ => {t | t ∘ Fin.cast (by simp) ∈ P₁.lfp M i₁})
      (fun i₂ => {t | t ∘ Fin.cast (by simp) ∈ P₂.lfp M i₂}) j
  have hR₁ : (fun q => {s | s ∘ Fin.cast (by simp) ∈ Rcomb (Fin.castAdd P₂.numIDB q)}) =
      P₁.lfp M := by
    funext q; ext s; simp [Rcomb, Function.comp_def]
  have hR₂ : (fun q => {s | s ∘ Fin.cast (by simp) ∈ Rcomb (Fin.natAdd P₁.numIDB q)}) =
      P₂.lfp M := by
    funext q; ext s; simp [Rcomb, Function.comp_def]
  have hle1 : (P₁.union P₂).lfp M ≤ Rcomb := ((P₁.union P₂).step M).lfp_le fun j => by
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · intro t ht
      rw [DatalogProgram.mem_step_iff] at ht
      rcases ht with ⟨r', hr', v, hbody, hhead⟩
      simp only [DatalogProgram.union, List.mem_append, List.mem_map] at hr'
      rcases hr' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · rw [DatalogRule.bodyHolds_mapRel, hR₁] at hbody
        rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)] at hhead
        simp only [Rcomb, Fin.addCases_left, Set.mem_ofPred_eq]
        rw [DatalogProgram.lfp, ← (P₁.step M).map_lfp, DatalogProgram.mem_step_iff]
        exact ⟨r, hr, v, hbody, hhead⟩
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
    · intro t ht
      rw [DatalogProgram.mem_step_iff] at ht
      rcases ht with ⟨r', hr', v, hbody, hhead⟩
      simp only [DatalogProgram.union, List.mem_append, List.mem_map] at hr'
      rcases hr' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      · rw [DatalogRule.bodyHolds_mapRel, hR₂] at hbody
        rw [DatalogRule.head_mapRel_iff (Fin.natAdd_injective _ _)] at hhead
        simp only [Rcomb, Fin.addCases_right, Set.mem_ofPred_eq]
        rw [DatalogProgram.lfp, ← (P₂.step M).map_lfp, DatalogProgram.mem_step_iff]
        exact ⟨r, hr, v, hbody, hhead⟩
  have hle2₁ : P₁.lfp M ≤ fun i₁ =>
      {t | t ∘ Fin.cast (by simp) ∈
        (P₁.union P₂).lfp M (Fin.castAdd P₂.numIDB i₁)} :=
    (P₁.step M).lfp_le fun i₁ t ht => by
      rw [DatalogProgram.mem_step_iff] at ht
      obtain ⟨r, hr, v, hbody, hhead⟩ := ht
      simp only [Set.mem_ofPred_eq]
      rw [DatalogProgram.lfp, ← ((P₁.union P₂).step M).map_lfp, DatalogProgram.mem_step_iff]
      refine ⟨r.mapRel (Fin.castAdd P₂.numIDB) (fun q => by simp),
        List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩), v, ?_, ?_⟩
      · rw [DatalogRule.bodyHolds_mapRel]; exact hbody
      · rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)]
        simpa [Function.comp_def] using hhead
  have hle2₂ : P₂.lfp M ≤ fun i₂ =>
      {t | t ∘ Fin.cast (by simp) ∈
        (P₁.union P₂).lfp M (Fin.natAdd P₁.numIDB i₂)} :=
    (P₂.step M).lfp_le fun i₂ t ht => by
      rw [DatalogProgram.mem_step_iff] at ht
      obtain ⟨r, hr, v, hbody, hhead⟩ := ht
      simp only [Set.mem_ofPred_eq]
      rw [DatalogProgram.lfp, ← ((P₁.union P₂).step M).map_lfp, DatalogProgram.mem_step_iff]
      refine ⟨r.mapRel (Fin.natAdd P₁.numIDB) (fun q => by simp),
        List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), v, ?_, ?_⟩
      · rw [DatalogRule.bodyHolds_mapRel]; exact hbody
      · rw [DatalogRule.head_mapRel_iff (Fin.natAdd_injective _ _)]
        simpa [Function.comp_def] using hhead
  refine ⟨fun i₁ => Set.ext fun t => ⟨fun ht => by simpa [Rcomb] using hle1 _ ht,
      fun ht => by simpa [Function.comp_def] using hle2₁ i₁ ht⟩,
    fun i₂ => Set.ext fun t => ⟨fun ht => by simpa [Rcomb] using hle1 _ ht,
      fun ht => by simpa [Function.comp_def] using hle2₂ i₂ ht⟩⟩

/-- Extend a program `P₀` with `extra` fresh IDBs of arities `arExtra` and new rules `newRules`. -/
abbrev DatalogProgram.extend (P₀ : DatalogProgram L) (extra : ℕ) (arExtra : Fin extra → ℕ)
    (newRules : List (DatalogRule L (Fin.append P₀.arity arExtra))) : DatalogProgram L where
  numIDB := P₀.numIDB + extra
  arity := Fin.append P₀.arity arExtra
  rules := newRules ++ P₀.rules.map (DatalogRule.mapRel (Fin.castAdd extra) (fun i => by simp))

theorem DatalogProgram.extend_numIDB (P₀ : DatalogProgram L) (extra : ℕ)
    (arExtra : Fin extra → ℕ)
    (newRules : List (DatalogRule L (Fin.append P₀.arity arExtra))) :
    (P₀.extend extra arExtra newRules).numIDB = P₀.numIDB + extra := rfl

theorem DatalogProgram.extend_arity (P₀ : DatalogProgram L) (extra : ℕ)
    (arExtra : Fin extra → ℕ)
    (newRules : List (DatalogRule L (Fin.append P₀.arity arExtra))) :
    (P₀.extend extra arExtra newRules).arity = Fin.append P₀.arity arExtra := rfl

theorem DatalogProgram.extend_rules (P₀ : DatalogProgram L) (extra : ℕ)
    (arExtra : Fin extra → ℕ)
    (newRules : List (DatalogRule L (Fin.append P₀.arity arExtra))) :
    (P₀.extend extra arExtra newRules).rules =
      newRules ++ P₀.rules.map (DatalogRule.mapRel (Fin.castAdd extra) (fun i => by simp)) :=
  rfl

theorem DatalogProgram.stage_extend_left {M : Type w} [L.Structure M]
    (P₀ : DatalogProgram L) (extra : ℕ) (arExtra : Fin extra → ℕ)
    (newRules : List (DatalogRule L (Fin.append P₀.arity arExtra)))
    (hnew : ∀ r ∈ newRules, P₀.numIDB ≤ r.head.rel.val) (m : ℕ) (i : Fin P₀.numIDB) :
    (P₀.extend extra arExtra newRules).stage M m (Fin.castAdd extra i) =
      {t | t ∘ Fin.cast (by simp) ∈ P₀.stage M m i} := by
  induction m generalizing i with
  | zero => ext t; simp [DatalogProgram.stage_zero, Pi.bot_apply]
  | succ m ih =>
    have hR : (fun j : Fin P₀.numIDB =>
        {s | s ∘ Fin.cast (by simp) ∈
          (P₀.extend extra arExtra newRules).stage M m (Fin.castAdd extra j)}) =
        P₀.stage M m := by
      funext j; rw [ih j]; ext s; simp [Function.comp_def]
    ext t
    simp only [DatalogProgram.stage_succ, DatalogProgram.mem_step_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r', hr', v, hbody, hhead⟩
      simp only [DatalogProgram.extend, List.mem_append, List.mem_map] at hr'
      rcases hr' with hr' | ⟨r₀, hr₀, rfl⟩
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        have := hnew r' hr'
        simp only [Fin.val_castAdd] at hv
        omega
      · rw [DatalogRule.bodyHolds_mapRel, hR] at hbody
        rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)] at hhead
        exact ⟨r₀, hr₀, v, hbody, hhead⟩
    · rintro ⟨r₀, hr₀, v, hbody, hhead⟩
      refine ⟨r₀.mapRel (Fin.castAdd extra) (fun j => by simp),
        List.mem_append_right _ (List.mem_map.mpr ⟨r₀, hr₀, rfl⟩), v, ?_, ?_⟩
      · rw [DatalogRule.bodyHolds_mapRel, hR]; exact hbody
      · rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)]
        exact hhead

theorem DatalogProgram.lfp_extend_left {M : Type w} [L.Structure M]
    (P₀ : DatalogProgram L) (extra : ℕ) (arExtra : Fin extra → ℕ)
    (newRules : List (DatalogRule L (Fin.append P₀.arity arExtra)))
    (hnew : ∀ r ∈ newRules, P₀.numIDB ≤ r.head.rel.val) (i : Fin P₀.numIDB) :
    (P₀.extend extra arExtra newRules).lfp M (Fin.castAdd extra i) =
      {t | t ∘ Fin.cast (by simp) ∈ P₀.lfp M i} := by
  let extR : RelInterp (P₀.extend extra arExtra newRules).arity M := fun j =>
    Fin.addCases (motive := fun q => Set (Fin (Fin.append P₀.arity arExtra q) → M))
      (fun j₁ => {t | t ∘ Fin.cast (by simp) ∈ P₀.lfp M j₁})
      (fun _ => Set.univ) j
  have hR : (fun q => {s | s ∘ Fin.cast (by simp) ∈ extR (Fin.castAdd extra q)}) =
      P₀.lfp M := by
    funext q; ext s; simp [extR, Function.comp_def]
  have hle1 : (P₀.extend extra arExtra newRules).lfp M ≤ extR :=
    ((P₀.extend extra arExtra newRules).step M).lfp_le fun j => by
      refine Fin.addCases (fun j₁ => ?_) (fun _ _ _ => by simp [extR]) j
      intro t ht
      rw [DatalogProgram.mem_step_iff] at ht
      rcases ht with ⟨r', hr', v, hbody, hhead⟩
      simp only [DatalogProgram.extend, List.mem_append, List.mem_map] at hr'
      rcases hr' with hr' | ⟨r₀, hr₀, rfl⟩
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        have := hnew r' hr'
        simp only [Fin.val_castAdd] at hv
        omega
      · rw [DatalogRule.bodyHolds_mapRel, hR] at hbody
        rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)] at hhead
        simp only [extR, Fin.addCases_left, Set.mem_ofPred_eq]
        rw [DatalogProgram.lfp, ← (P₀.step M).map_lfp, DatalogProgram.mem_step_iff]
        exact ⟨r₀, hr₀, v, hbody, hhead⟩
  have hle2 : P₀.lfp M ≤ fun j =>
      {s | s ∘ Fin.cast (by simp) ∈
        (P₀.extend extra arExtra newRules).lfp M (Fin.castAdd extra j)} :=
    (P₀.step M).lfp_le fun j s hs => by
      rw [DatalogProgram.mem_step_iff] at hs
      obtain ⟨r₀, hr₀, v, hbody, hhead⟩ := hs
      simp only [Set.mem_ofPred_eq]
      rw [DatalogProgram.lfp, ← ((P₀.extend extra arExtra newRules).step M).map_lfp,
        DatalogProgram.mem_step_iff]
      refine ⟨r₀.mapRel (Fin.castAdd extra) (fun q => by simp),
        List.mem_append_right _ (List.mem_map.mpr ⟨r₀, hr₀, rfl⟩), v, ?_, ?_⟩
      · rw [DatalogRule.bodyHolds_mapRel]; exact hbody
      · rw [DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _)]
        simpa [Function.comp_def] using hhead
  ext t
  exact ⟨fun ht => by simpa [extR] using hle1 (Fin.castAdd extra i) ht,
    fun ht => by simpa [Function.comp_def] using hle2 i ht⟩

end ProgramOps

/-! ### Proposition 2: Every first-order formula is equivalent to a bounded `DATALOG^r` formula -/

section Prop2

variable {L : Language.{u, v}}

/-- Open a bounded formula `φ : L.BoundedFormula (Fin free) k` to a formula over
`Fin (free + k)`. -/
@[expose]
def flatEval {M : Type w} [L.Structure M] {free k : ℕ}
    (φ : L.BoundedFormula (Fin free) k) (v : Fin (free + k) → M) : Prop :=
  φ.Realize (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd free)

theorem flatEval_def {M : Type w} [L.Structure M] {free k : ℕ}
    (φ : L.BoundedFormula (Fin free) k) (v : Fin (free + k) → M) :
    @flatEval L M _ free k φ v ↔
      φ.Realize (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd free) :=
  Iff.rfl

/-- Translate a bounded term over `Fin free ⊕ Fin k` to a term over `Fin (free + k)`. -/
@[expose]
def flatTerm {free k : ℕ} (t : L.Term (Fin free ⊕ Fin k)) : L.Term (Fin (free + k)) :=
  t.relabel finSumFinEquiv

theorem realize_flatTerm {M : Type w} [L.Structure M] {free k : ℕ}
    (t : L.Term (Fin free ⊕ Fin k)) (v : Fin (free + k) → M) :
    (flatTerm t).realize v = t.realize (Sum.elim (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd free)) := by
  rw [flatTerm, Term.realize_relabel]
  congr 1; funext s; cases s <;> simp

/-- Build a bounded `DATALOG^r` program computing both `φ` (at `pos`) and `¬ φ` (at `neg`)
simultaneously, stabilizing at a uniform stage `bound` on ALL structures (finite or infinite). -/
theorem boundedFormula_to_datalogR_pair.{w', u', v'} {L : Language.{u', v'}}
    {free k : ℕ} (φ : L.BoundedFormula (Fin free) k) :
    ∃ (P : DatalogProgram L) (pos neg : Fin P.numIDB)
      (hpos : P.arity pos = free + k) (hneg : P.arity neg = free + k) (bound : ℕ),
      P.IsDatalogR ∧
      (∀ (M : Type w') [L.Structure M] (n : ℕ), bound ≤ n →
        (∀ v : Fin (free + k) → M,
          v ∘ Fin.cast hpos ∈ P.stage M n pos ↔ flatEval φ v) ∧
        (∀ v : Fin (free + k) → M,
          v ∘ Fin.cast hneg ∈ P.stage M n neg ↔ ¬ flatEval φ v)) ∧
      (∀ (M : Type w') [L.Structure M],
        (∀ v : Fin (free + k) → M,
          v ∘ Fin.cast hpos ∈ P.lfp M pos ↔ flatEval φ v) ∧
        (∀ v : Fin (free + k) → M,
          v ∘ Fin.cast hneg ∈ P.lfp M neg ↔ ¬ flatEval φ v)) := by
  induction φ with
  | falsum =>
    rename_i k
    let P : DatalogProgram L :=
      { numIDB := 2
        arity := ![free + k, free + k]
        rules :=
          [ { width := free + k
              head := ⟨1, fun j => .var j⟩
              body := []
              lits := []
              foGuards := [] } ] }
    have hstep1 : ∀ (M : Type w') [L.Structure M] (R : RelInterp P.arity M),
        P.step M R 0 = ∅ ∧ P.step M R 1 = Set.univ := by
      intro M _ R
      constructor
      · ext t
        change (∃ r ∈ P.rules, ∃ v : Fin r.width → M, r.BodyHolds R v ∧
          (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ :
            Σ q, Fin (P.arity q) → M) = ⟨0, t⟩) ↔ False
        simp only [P, List.mem_singleton, iff_false, not_exists]
        rintro r ⟨rfl, v, _, hhead⟩
        have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        simp at hv
      · ext t
        change (∃ r ∈ P.rules, ∃ v : Fin r.width → M, r.BodyHolds R v ∧
          (⟨r.head.rel, fun j => (r.head.args j).realize v⟩ :
            Σ q, Fin (P.arity q) → M) = ⟨1, t⟩) ↔ True
        simp only [P, List.mem_singleton, iff_true]
        exact ⟨_, rfl, t, ⟨by simp, by simp, by simp⟩, rfl⟩
    refine ⟨P, 0, 1, rfl, rfl, 1, ?_, ?_, ?_⟩
    · intro r hr; simp only [P, List.mem_singleton] at hr; subst hr; rfl
    · intro M _ n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      rw [DatalogProgram.stage_succ]
      exact ⟨fun v => by simp [(hstep1 M _).1, flatEval, BoundedFormula.Realize],
        fun v => by simp [(hstep1 M _).2, flatEval, BoundedFormula.Realize]⟩
    · intro M _
      have hlfp : P.stage M 1 = P.lfp M := by
        refine le_antisymm (P.stage_le_lfp M 1) ((P.step M).lfp_le ?_)
        intro i t ht
        rw [DatalogProgram.stage_succ]
        fin_cases i
        · change t ∈ P.step M (P.stage M 1) 0 at ht
          rw [(hstep1 M _).1] at ht; exact ht.elim
        · change t ∈ P.step M (P.stage M 0) 1
          rw [(hstep1 M _).2]; trivial
      rw [← hlfp, DatalogProgram.stage_succ]
      exact ⟨fun v => by simp [(hstep1 M _).1, flatEval, BoundedFormula.Realize],
        fun v => by simp [(hstep1 M _).2, flatEval, BoundedFormula.Realize]⟩
  | equal t₁ t₂ =>
    rename_i k
    let P : DatalogProgram L :=
      { numIDB := 2
        arity := ![free + k, free + k]
        rules :=
          [ { width := free + k
              head := ⟨0, fun j => .var j⟩
              body := []
              lits := [Literal.eq (flatTerm t₁) (flatTerm t₂)]
              foGuards := [] }
          , { width := free + k
              head := ⟨1, fun j => .var j⟩
              body := []
              lits := [Literal.ne (flatTerm t₁) (flatTerm t₂)]
              foGuards := [] } ] }
    have hstep1 : ∀ (M : Type w') [L.Structure M] (R : RelInterp P.arity M),
        (∀ v : Fin (free + k) → M, v ∈ P.step M R 0 ↔ flatEval (t₁.bdEqual t₂) v) ∧
        (∀ v : Fin (free + k) → M, v ∈ P.step M R 1 ↔ ¬ flatEval (t₁.bdEqual t₂) v) := by
      intro M _ R
      constructor <;> intro v
      · change (∃ r ∈ P.rules, ∃ w : Fin r.width → M, r.BodyHolds R w ∧
          (⟨r.head.rel, fun j => (r.head.args j).realize w⟩ :
            Σ q, Fin (P.arity q) → M) = ⟨0, v⟩) ↔ flatEval (t₁.bdEqual t₂) v
        simp only [P, List.mem_cons, List.not_mem_nil, or_false, flatEval,
          BoundedFormula.realize_bdEqual]
        constructor
        · rintro ⟨r, rfl | rfl, w, hw, hh⟩
          · have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
            subst hweq
            have h1 := hw.2.1 _ (List.mem_singleton.mpr rfl)
            simpa [Literal.realize_eq, realize_flatTerm] using h1
          · have hv := congrArg Fin.val (congrArg Sigma.fst hh); simp at hv
        · intro h
          refine ⟨_, .inl rfl, v, ⟨by simp, ?_, by simp⟩, rfl⟩
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          simpa [Literal.realize_eq, realize_flatTerm] using h
      · change (∃ r ∈ P.rules, ∃ w : Fin r.width → M, r.BodyHolds R w ∧
          (⟨r.head.rel, fun j => (r.head.args j).realize w⟩ :
            Σ q, Fin (P.arity q) → M) = ⟨1, v⟩) ↔ ¬ flatEval (t₁.bdEqual t₂) v
        simp only [P, List.mem_cons, List.not_mem_nil, or_false, flatEval,
          BoundedFormula.realize_bdEqual]
        constructor
        · rintro ⟨r, rfl | rfl, w, hw, hh⟩
          · have hv := congrArg Fin.val (congrArg Sigma.fst hh); simp at hv
          · have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
            subst hweq
            have h1 := hw.2.1 _ (List.mem_singleton.mpr rfl)
            simpa [Literal.realize_ne, realize_flatTerm] using h1
        · intro h
          refine ⟨_, .inr rfl, v, ⟨by simp, ?_, by simp⟩, rfl⟩
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          simpa [Literal.realize_ne, realize_flatTerm] using h
    refine ⟨P, 0, 1, rfl, rfl, 1, ?_, ?_, ?_⟩
    · intro r hr; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · intro M _ n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      rw [DatalogProgram.stage_succ]
      exact hstep1 M (P.stage M m)
    · intro M _
      have hlfp : P.stage M 1 = P.lfp M := by
        refine le_antisymm (P.stage_le_lfp M 1) ((P.step M).lfp_le ?_)
        intro i t ht
        rw [DatalogProgram.stage_succ]
        fin_cases i
        · exact ((hstep1 M _).1 t).2 (((hstep1 M _).1 t).1 ht)
        · exact ((hstep1 M _).2 t).2 (((hstep1 M _).2 t).1 ht)
      rw [← hlfp, DatalogProgram.stage_succ]
      exact hstep1 M ⊥
  | rel relSym args =>
    rename_i k l
    let litPos : Literal L (Fin (free + k)) := ⟨true, .rel relSym (fun j => flatTerm (args j))⟩
    let litNeg : Literal L (Fin (free + k)) := ⟨false, .rel relSym (fun j => flatTerm (args j))⟩
    let P : DatalogProgram L :=
      { numIDB := 2
        arity := ![free + k, free + k]
        rules :=
          [ { width := free + k, head := ⟨0, fun j => .var j⟩, body := [],
              lits := [litPos], foGuards := [] }
          , { width := free + k, head := ⟨1, fun j => .var j⟩, body := [],
              lits := [litNeg], foGuards := [] } ] }
    have hstep1 : ∀ (M : Type w') [L.Structure M] (R : RelInterp P.arity M),
        (∀ v : Fin (free + k) → M, v ∈ P.step M R 0 ↔ flatEval (relSym.boundedFormula args) v) ∧
        (∀ v : Fin (free + k) → M,
          v ∈ P.step M R 1 ↔ ¬ flatEval (relSym.boundedFormula args) v) := by
      intro M _ R
      constructor <;> intro v
      · change (∃ r ∈ P.rules, ∃ w : Fin r.width → M, r.BodyHolds R w ∧
          (⟨r.head.rel, fun j => (r.head.args j).realize w⟩ :
            Σ q, Fin (P.arity q) → M) = ⟨0, v⟩) ↔ flatEval (relSym.boundedFormula args) v
        simp only [P, List.mem_cons, List.not_mem_nil, or_false, flatEval,
          BoundedFormula.realize_rel]
        constructor
        · rintro ⟨r, rfl | rfl, w, hw, hh⟩
          · have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
            subst hweq
            have h1 := hw.2.1 _ (List.mem_singleton.mpr rfl)
            simpa [litPos, Literal.realize_mk, AtomFormula.realize_equal,
              AtomFormula.realize_rel, realize_flatTerm] using h1
          · have hv := congrArg Fin.val (congrArg Sigma.fst hh); simp at hv
        · intro h
          refine ⟨_, .inl rfl, v, ⟨by simp, ?_, by simp⟩, rfl⟩
          intro lit hlit; simp only [List.mem_singleton] at hlit; subst hlit
          simpa [litPos, Literal.realize_mk, AtomFormula.realize_equal,
            AtomFormula.realize_rel, realize_flatTerm] using h
      · change (∃ r ∈ P.rules, ∃ w : Fin r.width → M, r.BodyHolds R w ∧
          (⟨r.head.rel, fun j => (r.head.args j).realize w⟩ :
            Σ q, Fin (P.arity q) → M) = ⟨1, v⟩) ↔ ¬ flatEval (relSym.boundedFormula args) v
        simp only [P, List.mem_cons, List.not_mem_nil, or_false, flatEval,
          BoundedFormula.realize_rel]
        constructor
        · rintro ⟨r, rfl | rfl, w, hw, hh⟩
          · have hv := congrArg Fin.val (congrArg Sigma.fst hh); simp at hv
          · have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
            subst hweq
            have h1 := hw.2.1 _ (List.mem_singleton.mpr rfl)
            simpa [litNeg, Literal.realize_mk, AtomFormula.realize_equal,
              AtomFormula.realize_rel, realize_flatTerm] using h1
        · intro h
          refine ⟨_, .inr rfl, v, ⟨by simp, ?_, by simp⟩, rfl⟩
          intro lit hlit; simp only [List.mem_singleton] at hlit; subst hlit
          simpa [litNeg, Literal.realize_mk, AtomFormula.realize_equal,
            AtomFormula.realize_rel, realize_flatTerm] using h
    refine ⟨P, 0, 1, rfl, rfl, 1, ?_, ?_, ?_⟩
    · intro r hr; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · intro M _ n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      rw [DatalogProgram.stage_succ]
      exact hstep1 M (P.stage M m)
    · intro M _
      have hlfp : P.stage M 1 = P.lfp M := by
        refine le_antisymm (P.stage_le_lfp M 1) ((P.step M).lfp_le ?_)
        intro i t ht
        rw [DatalogProgram.stage_succ]
        fin_cases i
        · exact ((hstep1 M _).1 t).2 (((hstep1 M _).1 t).1 ht)
        · exact ((hstep1 M _).2 t).2 (((hstep1 M _).2 t).1 ht)
      rw [← hlfp, DatalogProgram.stage_succ]
      exact hstep1 M ⊥
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rename_i k
    obtain ⟨P₁, p₁, n₁, hp₁, hn₁, b₁, hR₁, hst₁, hlfp₁⟩ := ih₁
    obtain ⟨P₂, p₂, n₂, hp₂, hn₂, b₂, hR₂, hst₂, hlfp₂⟩ := ih₂
    let arExtra : Fin 2 → ℕ := ![free + k, free + k]
    let posIdx : Fin ((P₁.union P₂).numIDB + 2) := Fin.natAdd (P₁.union P₂).numIDB 0
    let negIdx : Fin ((P₁.union P₂).numIDB + 2) := Fin.natAdd (P₁.union P₂).numIDB 1
    let idxP₁ : Fin ((P₁.union P₂).numIDB + 2) := Fin.castAdd 2 (Fin.castAdd P₂.numIDB p₁)
    let idxN₁ : Fin ((P₁.union P₂).numIDB + 2) := Fin.castAdd 2 (Fin.castAdd P₂.numIDB n₁)
    let idxP₂ : Fin ((P₁.union P₂).numIDB + 2) := Fin.castAdd 2 (Fin.natAdd P₁.numIDB p₂)
    let idxN₂ : Fin ((P₁.union P₂).numIDB + 2) := Fin.castAdd 2 (Fin.natAdd P₁.numIDB n₂)
    have harP₁ : Fin.append (P₁.union P₂).arity arExtra idxP₁ = free + k := by
      simp [idxP₁, hp₁]
    have harN₁ : Fin.append (P₁.union P₂).arity arExtra idxN₁ = free + k := by
      simp [idxN₁, hn₁]
    have harP₂ : Fin.append (P₁.union P₂).arity arExtra idxP₂ = free + k := by
      simp [idxP₂, hp₂]
    have harN₂ : Fin.append (P₁.union P₂).arity arExtra idxN₂ = free + k := by
      simp [idxN₂, hn₂]
    have harPos : Fin.append (P₁.union P₂).arity arExtra posIdx = free + k := by
      simp [arExtra, posIdx]
    have harNeg : Fin.append (P₁.union P₂).arity arExtra negIdx = free + k := by
      simp [arExtra, negIdx]
    let aP₁ : RevisedAtom L (Fin.append (P₁.union P₂).arity arExtra) (Fin (free + k)) :=
      RevisedAtom.ofAtom ⟨idxP₁, fun j => .var (Fin.cast harP₁ j)⟩
    let aN₁ : RevisedAtom L (Fin.append (P₁.union P₂).arity arExtra) (Fin (free + k)) :=
      RevisedAtom.ofAtom ⟨idxN₁, fun j => .var (Fin.cast harN₁ j)⟩
    let aP₂ : RevisedAtom L (Fin.append (P₁.union P₂).arity arExtra) (Fin (free + k)) :=
      RevisedAtom.ofAtom ⟨idxP₂, fun j => .var (Fin.cast harP₂ j)⟩
    let aN₂ : RevisedAtom L (Fin.append (P₁.union P₂).arity arExtra) (Fin (free + k)) :=
      RevisedAtom.ofAtom ⟨idxN₂, fun j => .var (Fin.cast harN₂ j)⟩
    let rPos1 : DatalogRule L (Fin.append (P₁.union P₂).arity arExtra) :=
      { width := free + k
        head := ⟨posIdx, fun j => .var (Fin.cast harPos j)⟩
        body := [aN₁], lits := [], foGuards := [] }
    let rPos2 : DatalogRule L (Fin.append (P₁.union P₂).arity arExtra) :=
      { width := free + k
        head := ⟨posIdx, fun j => .var (Fin.cast harPos j)⟩
        body := [aP₂], lits := [], foGuards := [] }
    let rNeg : DatalogRule L (Fin.append (P₁.union P₂).arity arExtra) :=
      { width := free + k
        head := ⟨negIdx, fun j => .var (Fin.cast harNeg j)⟩
        body := [aP₁, aN₂], lits := [], foGuards := [] }
    let newRules : List (DatalogRule L (Fin.append (P₁.union P₂).arity arExtra)) :=
      [rPos1, rPos2, rNeg]
    have hnew : ∀ r ∈ newRules, (P₁.union P₂).numIDB ≤ r.head.rel.val := by
      intro r hr
      simp only [newRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [rPos1, rPos2, rNeg, posIdx, negIdx]
    have hR : ((P₁.union P₂).extend 2 arExtra newRules).IsDatalogR := by
      intro r hr
      simp only [DatalogProgram.extend, newRules, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hr
      rcases hr with (rfl | rfl | rfl) | ⟨r₀, (⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩), rfl⟩
      · rfl
      · rfl
      · rfl
      · exact hR₁ r₁ hr₁
      · exact hR₂ r₂ hr₂
    have hStepTop : ∀ (M : Type w') [L.Structure M]
        (R : RelInterp ((P₁.union P₂).extend 2 arExtra newRules).arity M)
        (v : Fin (free + k) → M),
        (v ∘ Fin.cast harPos ∈ ((P₁.union P₂).extend 2 arExtra newRules).step M R posIdx ↔
          v ∘ Fin.cast harN₁ ∈ R idxN₁ ∨ v ∘ Fin.cast harP₂ ∈ R idxP₂) ∧
        (v ∘ Fin.cast harNeg ∈ ((P₁.union P₂).extend 2 arExtra newRules).step M R negIdx ↔
          v ∘ Fin.cast harP₁ ∈ R idxP₁ ∧ v ∘ Fin.cast harN₂ ∈ R idxN₂) := by
      intro M _ R v
      constructor
      · rw [DatalogProgram.mem_step_iff]
        constructor
        · rintro ⟨r', hr', w, hbody, hhead⟩
          simp only [DatalogProgram.extend, newRules, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map] at hr'
          rcases hr' with (rfl | rfl | rfl) | ⟨r₀, _, rfl⟩
          · have hweq : w = v := funext fun j => by
              have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast harPos.symm j)
              simpa [rPos1] using this
            subst hweq
            left
            have := hbody.1 aN₁ (by simp [rPos1])
            rw [RevisedAtom.holds_ofAtom] at this
            simpa [RelAtom.holds_def, Function.comp_def] using this
          · have hweq : w = v := funext fun j => by
              have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast harPos.symm j)
              simpa [rPos2] using this
            subst hweq
            right
            have := hbody.1 aP₂ (by simp [rPos2])
            rw [RevisedAtom.holds_ofAtom] at this
            simpa [RelAtom.holds_def, Function.comp_def] using this
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp [rNeg, posIdx, negIdx] at hv
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp only [Fin.val_castAdd, posIdx, Fin.val_natAdd] at hv
            omega
        · rintro (h | h)
          · refine ⟨rPos1, List.mem_append_left _ (by simp [newRules]), v,
              ⟨?_, by simp [rPos1], by simp [rPos1]⟩, rfl⟩
            intro α hα; simp only [rPos1, List.mem_singleton] at hα; subst hα
            rw [RevisedAtom.holds_ofAtom]; exact h
          · refine ⟨rPos2, List.mem_append_left _ (by simp [newRules]), v,
              ⟨?_, by simp [rPos2], by simp [rPos2]⟩, rfl⟩
            intro α hα; simp only [rPos2, List.mem_singleton] at hα; subst hα
            rw [RevisedAtom.holds_ofAtom]; exact h
      · rw [DatalogProgram.mem_step_iff]
        constructor
        · rintro ⟨r', hr', w, hbody, hhead⟩
          simp only [DatalogProgram.extend, newRules, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map] at hr'
          rcases hr' with (rfl | rfl | rfl) | ⟨r₀, _, rfl⟩
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp [rPos1, posIdx, negIdx] at hv
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp [rPos2, posIdx, negIdx] at hv
          · have hweq : w = v := funext fun j => by
              have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast harNeg.symm j)
              simpa [rNeg] using this
            subst hweq
            have h1 := hbody.1 aP₁ (by simp [rNeg])
            have h2 := hbody.1 aN₂ (by simp [rNeg])
            rw [RevisedAtom.holds_ofAtom] at h1 h2
            exact ⟨by simpa [RelAtom.holds_def, Function.comp_def] using h1,
              by simpa [RelAtom.holds_def, Function.comp_def] using h2⟩
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp only [Fin.val_castAdd, negIdx, Fin.val_natAdd] at hv
            omega
        · rintro ⟨h1, h2⟩
          refine ⟨rNeg, List.mem_append_left _ (by simp [newRules]), v,
            ⟨?_, by simp [rNeg], by simp [rNeg]⟩, rfl⟩
          intro α hα; simp only [rNeg, List.mem_cons, List.not_mem_nil, or_false] at hα
          rcases hα with rfl | rfl <;> rw [RevisedAtom.holds_ofAtom]
          · exact h1
          · exact h2
    refine ⟨(P₁.union P₂).extend 2 arExtra newRules, posIdx, negIdx, harPos, harNeg,
      max b₁ b₂ + 1, hR, ?_, ?_⟩
    · intro M _ n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      have hmb₁ : b₁ ≤ m := by omega
      have hmb₂ : b₂ ≤ m := by omega
      constructor <;> intro v
      · rw [DatalogProgram.stage_succ, (hStepTop M _ v).1]
        dsimp only [idxN₁, idxP₂]
        rw [DatalogProgram.stage_extend_left _ _ _ _ hnew,
          DatalogProgram.stage_extend_left _ _ _ _ hnew, DatalogProgram.stage_union]
        simp only [Fin.addCases_left, Fin.addCases_right, Set.mem_ofPred_eq,
          Function.comp_def, Fin.cast_cast]
        have h1 := (hst₁ M m hmb₁).2 v
        have h2 := (hst₂ M m hmb₂).1 v
        simp only [Function.comp_def] at h1 h2
        rw [h1, h2]
        simp only [flatEval, BoundedFormula.realize_imp]
        tauto
      · rw [DatalogProgram.stage_succ, (hStepTop M _ v).2]
        dsimp only [idxP₁, idxN₂]
        rw [DatalogProgram.stage_extend_left _ _ _ _ hnew,
          DatalogProgram.stage_extend_left _ _ _ _ hnew, DatalogProgram.stage_union]
        simp only [Fin.addCases_left, Fin.addCases_right, Set.mem_ofPred_eq,
          Function.comp_def, Fin.cast_cast]
        have h1 := (hst₁ M m hmb₁).1 v
        have h2 := (hst₂ M m hmb₂).2 v
        simp only [Function.comp_def] at h1 h2
        rw [h1, h2]
        simp only [flatEval, BoundedFormula.realize_imp]
        tauto
    · intro M _
      constructor <;> intro v
      · rw [DatalogProgram.lfp, ← (((P₁.union P₂).extend 2 arExtra newRules).step M).map_lfp,
          (hStepTop M _ v).1]
        change _ ∈ ((P₁.union P₂).extend 2 arExtra newRules).lfp M (Fin.castAdd 2 _) ∨
          _ ∈ ((P₁.union P₂).extend 2 arExtra newRules).lfp M (Fin.castAdd 2 _) ↔ _
        rw [DatalogProgram.lfp_extend_left _ _ _ _ hnew,
          DatalogProgram.lfp_extend_left _ _ _ _ hnew,
          (DatalogProgram.lfp_union P₁ P₂).1, (DatalogProgram.lfp_union P₁ P₂).2]
        simp only [Set.mem_ofPred_eq, Function.comp_def, Fin.cast_cast]
        have h1 := (hlfp₁ M).2 v
        have h2 := (hlfp₂ M).1 v
        simp only [Function.comp_def] at h1 h2
        rw [h1, h2]
        simp only [flatEval, BoundedFormula.realize_imp]
        tauto
      · rw [DatalogProgram.lfp, ← (((P₁.union P₂).extend 2 arExtra newRules).step M).map_lfp,
          (hStepTop M _ v).2]
        change _ ∈ ((P₁.union P₂).extend 2 arExtra newRules).lfp M (Fin.castAdd 2 _) ∧
          _ ∈ ((P₁.union P₂).extend 2 arExtra newRules).lfp M (Fin.castAdd 2 _) ↔ _
        rw [DatalogProgram.lfp_extend_left _ _ _ _ hnew,
          DatalogProgram.lfp_extend_left _ _ _ _ hnew,
          (DatalogProgram.lfp_union P₁ P₂).1, (DatalogProgram.lfp_union P₁ P₂).2]
        simp only [Set.mem_ofPred_eq, Function.comp_def, Fin.cast_cast]
        have h1 := (hlfp₁ M).1 v
        have h2 := (hlfp₂ M).2 v
        simp only [Function.comp_def] at h1 h2
        rw [h1, h2]
        simp only [flatEval, BoundedFormula.realize_imp]
        tauto
  | all ψ ih =>
    rename_i k
    obtain ⟨P₁, p₁, n₁, hp₁, hn₁, b₁, hR₁, hst₁, hlfp₁⟩ := ih
    let arExtra : Fin 2 → ℕ := ![free + k, free + k]
    let posIdx : Fin (P₁.numIDB + 2) := Fin.natAdd P₁.numIDB 0
    let negIdx : Fin (P₁.numIDB + 2) := Fin.natAdd P₁.numIDB 1
    let idxP₁ : Fin (P₁.numIDB + 2) := Fin.castAdd 2 p₁
    let idxN₁ : Fin (P₁.numIDB + 2) := Fin.castAdd 2 n₁
    have harP₁ : Fin.append P₁.arity arExtra idxP₁ = free + k + 1 := by
      simp [idxP₁, hp₁]; omega
    have harN₁ : Fin.append P₁.arity arExtra idxN₁ = free + k + 1 := by
      simp [idxN₁, hn₁]; omega
    have harPos : Fin.append P₁.arity arExtra posIdx = free + k := by simp [arExtra, posIdx]
    have harNeg : Fin.append P₁.arity arExtra negIdx = free + k := by simp [arExtra, negIdx]
    let snocTermPos :
        Fin (Fin.append P₁.arity arExtra idxP₁) → L.Term (Fin (free + k) ⊕ Fin 1) := fun j =>
      Fin.lastCases (.var (.inr 0)) (fun q => .var (.inl q)) (Fin.cast harP₁ j)
    let snocTermNeg :
        Fin (Fin.append P₁.arity arExtra idxN₁) → L.Term (Fin (free + k + 1)) := fun j =>
      .var (Fin.cast harN₁ j)
    let aPos : RevisedAtom L (Fin.append P₁.arity arExtra) (Fin (free + k)) :=
      ⟨1, idxP₁, snocTermPos⟩
    let aNeg : RevisedAtom L (Fin.append P₁.arity arExtra) (Fin (free + k + 1)) :=
      RevisedAtom.ofAtom ⟨idxN₁, snocTermNeg⟩
    let rPos : DatalogRule L (Fin.append P₁.arity arExtra) :=
      { width := free + k
        head := ⟨posIdx, fun j => .var (Fin.cast harPos j)⟩
        body := [aPos], lits := [], foGuards := [] }
    let rNeg : DatalogRule L (Fin.append P₁.arity arExtra) :=
      { width := free + k + 1
        head := ⟨negIdx, fun j => .var (Fin.castSucc (Fin.cast harNeg j))⟩
        body := [aNeg], lits := [], foGuards := [] }
    let newRules : List (DatalogRule L (Fin.append P₁.arity arExtra)) := [rPos, rNeg]
    have hnew : ∀ r ∈ newRules, P₁.numIDB ≤ r.head.rel.val := by
      intro r hr
      simp only [newRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [rPos, rNeg, posIdx, negIdx]
    have hR : (P₁.extend 2 arExtra newRules).IsDatalogR := by
      intro r hr
      simp only [DatalogProgram.extend, newRules, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hr
      rcases hr with (rfl | rfl) | ⟨r₀, hr₀, rfl⟩
      · rfl
      · rfl
      · exact hR₁ r₀ hr₀
    have hSnocEval : ∀ (M : Type w') [L.Structure M] (v : Fin (free + k) → M) (y : M),
        flatEval ψ (Fin.snoc v y ∘ Fin.cast (Nat.add_assoc free k 1).symm) ↔
          ψ.Realize (v ∘ Fin.castAdd k) (Fin.snoc (v ∘ Fin.natAdd free) y) := by
      intro M _ v y
      unfold flatEval
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) ?_ ?_)
      · funext i
        have hi : Fin.cast (Nat.add_assoc free k 1).symm (Fin.castAdd (k + 1) i) =
            Fin.castSucc (Fin.castAdd k i) := Fin.ext rfl
        change (Fin.snoc v y : Fin (free + k + 1) → M)
          (Fin.cast (Nat.add_assoc free k 1).symm (Fin.castAdd (k + 1) i)) = v (Fin.castAdd k i)
        rw [hi, Fin.snoc_castSucc]
      · funext j
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · have hj : Fin.cast (Nat.add_assoc free k 1).symm (Fin.natAdd free (Fin.last k)) =
              Fin.last (free + k) := Fin.ext (by simp)
          change (Fin.snoc v y : Fin (free + k + 1) → M)
            (Fin.cast (Nat.add_assoc free k 1).symm (Fin.natAdd free (Fin.last k))) =
            (Fin.snoc (v ∘ Fin.natAdd free) y : Fin (k + 1) → M) (Fin.last k)
          rw [hj, Fin.snoc_last, Fin.snoc_last]
        · have hj : Fin.cast (Nat.add_assoc free k 1).symm (Fin.natAdd free (Fin.castSucc j₀)) =
              Fin.castSucc (Fin.natAdd free j₀) := Fin.ext (by simp)
          change (Fin.snoc v y : Fin (free + k + 1) → M)
            (Fin.cast (Nat.add_assoc free k 1).symm (Fin.natAdd free (Fin.castSucc j₀))) =
            (Fin.snoc (v ∘ Fin.natAdd free) y : Fin (k + 1) → M) (Fin.castSucc j₀)
          rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have hStepTop : ∀ (M : Type w') [L.Structure M]
        (R : RelInterp (P₁.extend 2 arExtra newRules).arity M) (v : Fin (free + k) → M),
        (v ∘ Fin.cast harPos ∈ (P₁.extend 2 arExtra newRules).step M R posIdx ↔
          ∀ y : M, Fin.snoc v y ∘ Fin.cast harP₁ ∈ R idxP₁) ∧
        (v ∘ Fin.cast harNeg ∈ (P₁.extend 2 arExtra newRules).step M R negIdx ↔
          ∃ y : M, Fin.snoc v y ∘ Fin.cast harN₁ ∈ R idxN₁) := by
      intro M _ R v
      constructor
      · rw [DatalogProgram.mem_step_iff]
        constructor
        · rintro ⟨r', hr', w, hbody, hhead⟩
          simp only [DatalogProgram.extend, newRules, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map] at hr'
          rcases hr' with (rfl | rfl) | ⟨r₀, _, rfl⟩
          · have hweq : w = v := funext fun j => by
              have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast harPos.symm j)
              simpa [rPos] using this
            subst hweq
            intro y
            have hy := hbody.1 aPos (by simp [rPos]) (fun _ => y)
            convert hy using 1
            funext j
            dsimp only [aPos, snocTermPos, Function.comp_def]
            generalize Fin.cast harP₁ j = j'
            refine Fin.lastCases ?_ (fun q => ?_) j'
            · simp
            · simp
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp [rNeg, posIdx, negIdx] at hv
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp only [Fin.val_castAdd, posIdx, Fin.val_natAdd] at hv
            omega
        · intro hall
          refine ⟨rPos, List.mem_append_left _ (by simp [newRules]), v,
            ⟨?_, by simp [rPos], by simp [rPos]⟩, rfl⟩
          intro α hα; simp only [rPos, List.mem_singleton] at hα; subst hα
          intro u
          have hu := hall (u 0)
          convert hu using 1
          funext j
          dsimp only [aPos, snocTermPos, Function.comp_def]
          generalize Fin.cast harP₁ j = j'
          refine Fin.lastCases ?_ (fun q => ?_) j'
          · simp
          · simp
      · rw [DatalogProgram.mem_step_iff]
        constructor
        · rintro ⟨r', hr', w, hbody, hhead⟩
          simp only [DatalogProgram.extend, newRules, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map] at hr'
          rcases hr' with (rfl | rfl) | ⟨r₀, _, rfl⟩
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp [rPos, posIdx, negIdx] at hv
          · have hweq : ∀ q : Fin (free + k), w (Fin.castSucc q) = v q := fun q => by
              have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast harNeg.symm q)
              simpa [rNeg] using this
            refine ⟨w (Fin.last (free + k)), ?_⟩
            have h1 := hbody.1 aNeg (by simp [rNeg])
            rw [RevisedAtom.holds_ofAtom, RelAtom.holds_def] at h1
            convert h1 using 1
            funext j
            dsimp only [aNeg, snocTermNeg, Term.realize_var, Function.comp_def]
            generalize Fin.cast harN₁ j = j'
            refine Fin.lastCases ?_ (fun q => ?_) j'
            · simp
            · simp [hweq]
          · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
            simp only [Fin.val_castAdd, negIdx, Fin.val_natAdd] at hv
            omega
        · rintro ⟨y, hy⟩
          refine ⟨rNeg, List.mem_append_left _ (by simp [newRules]), Fin.snoc v y,
            ⟨?_, by simp [rNeg], by simp [rNeg]⟩, ?_⟩
          · intro α hα; simp only [rNeg, List.mem_singleton] at hα; subst hα
            rw [RevisedAtom.holds_ofAtom]
            exact hy
          · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
            simp [rNeg]
    refine ⟨P₁.extend 2 arExtra newRules, posIdx, negIdx, harPos, harNeg, b₁ + 1, hR, ?_, ?_⟩
    · intro M _ n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      have hmb : b₁ ≤ m := by omega
      constructor <;> intro v
      · rw [DatalogProgram.stage_succ, (hStepTop M _ v).1]
        dsimp only [idxP₁]
        simp only [DatalogProgram.stage_extend_left _ _ _ _ hnew, Set.mem_ofPred_eq]
        simp only [flatEval, BoundedFormula.realize_all]
        refine forall_congr' fun y => ?_
        refine Iff.trans ?_ (hSnocEval M v y)
        convert (hst₁ M m hmb).1 (Fin.snoc v y ∘ Fin.cast (Nat.add_assoc free k 1).symm) using 1
        exact iff_of_eq (congrArg (· ∈ _) (funext fun j => congrArg (Fin.snoc v y) (Fin.ext rfl)))
      · rw [DatalogProgram.stage_succ, (hStepTop M _ v).2]
        dsimp only [idxN₁]
        simp only [DatalogProgram.stage_extend_left _ _ _ _ hnew, Set.mem_ofPred_eq]
        simp only [flatEval, BoundedFormula.realize_all, not_forall]
        refine exists_congr fun y => ?_
        refine Iff.trans ?_ (not_congr (hSnocEval M v y))
        convert (hst₁ M m hmb).2 (Fin.snoc v y ∘ Fin.cast (Nat.add_assoc free k 1).symm) using 1
        exact iff_of_eq (congrArg (· ∈ _) (funext fun j => congrArg (Fin.snoc v y) (Fin.ext rfl)))
    · intro M _
      constructor <;> intro v
      · rw [DatalogProgram.lfp, ← ((P₁.extend 2 arExtra newRules).step M).map_lfp,
          (hStepTop M _ v).1]
        change (∀ y, _ ∈ (P₁.extend 2 arExtra newRules).lfp M (Fin.castAdd 2 p₁)) ↔ _
        simp only [DatalogProgram.lfp_extend_left _ _ _ _ hnew, Set.mem_ofPred_eq]
        simp only [flatEval, BoundedFormula.realize_all]
        refine forall_congr' fun y => ?_
        refine Iff.trans ?_ (hSnocEval M v y)
        convert (hlfp₁ M).1 (Fin.snoc v y ∘ Fin.cast (Nat.add_assoc free k 1).symm) using 1
        exact iff_of_eq (congrArg (· ∈ _) (funext fun j => congrArg (Fin.snoc v y) (Fin.ext rfl)))
      · rw [DatalogProgram.lfp, ← ((P₁.extend 2 arExtra newRules).step M).map_lfp,
          (hStepTop M _ v).2]
        change (∃ y, _ ∈ (P₁.extend 2 arExtra newRules).lfp M (Fin.castAdd 2 n₁)) ↔ _
        simp only [DatalogProgram.lfp_extend_left _ _ _ _ hnew, Set.mem_ofPred_eq]
        simp only [flatEval, BoundedFormula.realize_all, not_forall]
        refine exists_congr fun y => ?_
        refine Iff.trans ?_ (not_congr (hSnocEval M v y))
        convert (hlfp₁ M).2 (Fin.snoc v y ∘ Fin.cast (Nat.add_assoc free k 1).symm) using 1
        exact iff_of_eq (congrArg (· ∈ _) (funext fun j => congrArg (Fin.snoc v y) (Fin.ext rfl)))

/-- **Proposition 2** (`pro:FOeqToBndD^r`, `revisedhorn.tex:634-686`):
Every first-order formula `φ : L.Formula (Fin free)` is equivalent on all structures to a bounded
`DATALOG^r` formula. -/
theorem prop2_fo_equiv_bounded_datalogR {free : ℕ} (φ : L.Formula (Fin free)) :
    ∃ F : DatalogFormula L free,
      F.prog.IsDatalogR ∧
      F.IsBounded.{w} ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ φ.Realize a := by
  obtain ⟨P, pos, _, hpos, _, bound, hR, hst, hlfp⟩ :=
    boundedFormula_to_datalogR_pair.{w} φ
  have hflat : ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
      flatEval φ a ↔ φ.Realize a := fun M _ a => by
    unfold flatEval Formula.Realize
    exact iff_of_eq
      (congrArg₂ (BoundedFormula.Realize φ) (funext fun _ => rfl) (Subsingleton.elim _ _))
  refine ⟨⟨P, pos, hpos⟩, hR, ⟨bound, fun M _ _ a => ?_⟩, fun M _ a => ?_⟩
  · change a ∘ Fin.cast hpos ∈ P.stage M bound pos ↔ a ∘ Fin.cast hpos ∈ P.lfp M pos
    rw [(hst M bound le_rfl).1 a, (hlfp M).1 a]
  · change a ∘ Fin.cast hpos ∈ P.lfp M pos ↔ φ.Realize a
    rw [(hlfp M).1 a, hflat M a]

end Prop2

end Papers.arxiv_2209_04837
