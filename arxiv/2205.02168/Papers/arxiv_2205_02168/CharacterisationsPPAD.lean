module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SignedMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Unary Nullstellensatz and `PPAD^{dt}` (Section 6.1, Lemmas 4–5, Theorem `thm:unaryns-ppad`)

Proves Lemma 4 (`lemma_ppad_to_unary_ns`), Lemma 5 (`lemma_unary_ns_to_ppad`),
Theorem `thm:unaryns-ppad` (`theorem_unaryns_ppad`), and its corollary (`corollary_unaryns_ppad`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Section 6.1: Unary Nullstellensatz and `PPAD^{dt}` (Lemmas 4–5,
  Theorem `thm:unaryns-ppad`) -/

/-- Helper: compute the `EoL` balance `S_v(x) ∈ {-1, 0, 1}` together with a solution clause index
when `S_v(x) ≠ 0`, using depth `≤ 5 * d` (`main.tex:1007-1016`). -/
@[expose] public def eolNodeTree {V O : Type*} {L : ℕ}
    (succ pred : Fin L → DecisionTree V (Fin L)) (sol : Fin L → DecisionTree V O) (v : Fin L) :
    DecisionTree V (ℤ × Option O) :=
  (succ v).bind fun u =>
    (pred v).bind fun w =>
      (pred u).bind fun pu =>
        (succ w).bind fun sw =>
          let hasOut : Bool := decide (u.val ≠ 0 ∧ pu = v)
          let hasIn : Bool := decide (v.val ≠ 0 ∧ sw = v)
          let bal : ℤ :=
            if v.val = 0 then
              if hasOut then 0 else 1
            else if hasIn && !hasOut then 1
            else if !hasIn && hasOut then -1
            else 0
          if bal = 0 then DecisionTree.leaf (0, none)
          else (sol v).map fun o => (bal, some o)

public theorem depth_eolNodeTree_le {V O : Type*} {L d : ℕ}
    (succ pred : Fin L → DecisionTree V (Fin L)) (sol : Fin L → DecisionTree V O)
    (hs : ∀ u, (succ u).depth ≤ d) (hp : ∀ u, (pred u).depth ≤ d) (hg : ∀ u, (sol u).depth ≤ d)
    (v : Fin L) :
    (eolNodeTree succ pred sol v).depth ≤ 5 * d := by
  unfold eolNodeTree
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := 4 * d) fun u => ?_) (by have := hs v; omega)
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := 3 * d) fun w => ?_) (by have := hp v; omega)
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d) fun pu => ?_)
    (by have := hp u; omega)
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun sw => ?_) (by have := hs w; omega)
  dsimp +zeta only
  split_ifs <;> simp [DecisionTree.depth_leaf, DecisionTree.depth_map, hg v]

public theorem eval_eolNodeTree_eq {V O : Type*} {L : ℕ}
    (succ pred : Fin L → DecisionTree V (Fin L)) (sol : Fin L → DecisionTree V O)
    (v : Fin L) (x : V → Bool) :
    (eolNodeTree succ pred sol v).eval x =
      let hasOut : Prop := ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
      let hasIn : Prop := v.val ≠ 0 ∧ (succ ((pred v).eval x)).eval x = v
      let bal : ℤ :=
        if v.val = 0 then (if hasOut then 0 else 1)
        else if hasIn ∧ ¬ hasOut then 1
        else if ¬ hasIn ∧ hasOut then -1
        else 0
      if bal = 0 then (0, none) else (bal, some ((sol v).eval x)) := by
  unfold eolNodeTree
  simp only [DecisionTree.eval_bind]
  by_cases hv0 : v.val = 0
  · by_cases ho : ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
    · have hho := iff_true_intro ho
      simp only [hho]; simp [hv0, DecisionTree.eval_leaf]
    · have hho := iff_false_intro ho
      simp only [hho]; simp [hv0, DecisionTree.eval_map]
  · by_cases hi : v.val ≠ 0 ∧ (succ ((pred v).eval x)).eval x = v
    · have hhi := iff_true_intro hi
      by_cases ho : ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
      · have hho := iff_true_intro ho
        simp only [hhi, hho]; simp [hv0, DecisionTree.eval_leaf]
      · have hho := iff_false_intro ho
        simp only [hhi, hho]; simp [hv0, DecisionTree.eval_map]
    · have hhi := iff_false_intro hi
      by_cases ho : ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
      · have hho := iff_true_intro ho
        simp only [hhi, hho]; simp [hv0, DecisionTree.eval_map]
      · have hho := iff_false_intro ho
        simp only [hhi, hho]; simp [hv0, DecisionTree.eval_leaf]

public theorem sum_eolNodeTree_fst {V O : Type*} {L : ℕ} [NeZero L]
    (succ pred : Fin L → DecisionTree V (Fin L)) (sol : Fin L → DecisionTree V O)
    (x : V → Bool) :
    (∑ v : Fin L, ((eolNodeTree succ pred sol v).eval x).1) = 1 := by
  let y : LineVar L → Bool := fun
    | (false, u, t) => bitOfNat (finBits L) ((succ u).eval x).val t
    | (true, u, t) => bitOfNat (finBits L) ((pred u).eval x).val t
  have hsucc : ∀ u, lineSucc y u = (succ u).eval x := fun u => by
    simp only [lineSucc_eq_decodeFin, decodeFin_eq_dite]
    have hlt : ((succ u).eval x).val < 2 ^ finBits L :=
      lt_of_lt_of_le ((succ u).eval x).isLt (le_two_pow_finBits L)
    simp [y, decodeNat_bitOfNat hlt, ((succ u).eval x).isLt]
  have hpred : ∀ u, linePred y u = (pred u).eval x := fun u => by
    simp only [linePred_eq_decodeFin, decodeFin_eq_dite]
    have hlt : ((pred u).eval x).val < 2 ^ finBits L :=
      lt_of_lt_of_le ((pred u).eval x).isLt (le_two_pow_finBits L)
    simp [y, decodeNat_bitOfNat hlt, ((pred u).eval x).isLt]
  have hval : ∀ v : Fin L,
      ((eolNodeTree succ pred sol v).eval x).1 =
        (if v.val = 0 then (1 : ℤ) else 0) +
        (if lineHasIn y v then 1 else 0) - (if lineHasOut y v then 1 else 0) := by
    intro v
    rw [eval_eolNodeTree_eq]
    simp only [lineHasOut_iff, lineHasIn_iff, hsucc, hpred]
    by_cases hv0 : v.val = 0
    · have hni : (v.val ≠ 0 ∧ (succ ((pred v).eval x)).eval x = v) ↔ False :=
        iff_false_intro (fun h => h.1 hv0)
      by_cases ho : ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
      · have hho := iff_true_intro ho
        simp only [hho, hni]; simp [hv0]
      · have hho := iff_false_intro ho
        simp only [hho, hni]; simp [hv0]
    · by_cases hi : v.val ≠ 0 ∧ (succ ((pred v).eval x)).eval x = v
      · have hhi := iff_true_intro hi
        by_cases ho : ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
        · have hho := iff_true_intro ho
          simp only [hhi, hho]; simp [hv0]
        · have hho := iff_false_intro ho
          simp only [hhi, hho]; simp [hv0]
      · have hhi := iff_false_intro hi
        by_cases ho : ((succ v).eval x).val ≠ 0 ∧ (pred ((succ v).eval x)).eval x = v
        · have hho := iff_true_intro ho
          simp only [hhi, hho]; simp [hv0]
        · have hho := iff_false_intro ho
          simp only [hhi, hho]; simp [hv0]
  simp_rw [hval]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcard_eq : (∑ v : Fin L, if lineHasIn y v then (1 : ℤ) else 0) =
      ∑ v : Fin L, if lineHasOut y v then (1 : ℤ) else 0 := by
    simp only [Finset.sum_boole]
    exact_mod_cast (line_card_hasOut_eq_hasIn y).symm
  have hzero : (∑ v : Fin L, if v.val = 0 then (1 : ℤ) else 0) = 1 := by
    let z : Fin L := ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro v _ hne
      have : v.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ z) hnot
  omega

private theorem dtLeaves_bind_snd {V α β : Type*} (t : DecisionTree V α)
    (f : α → DecisionTree V β) (q : List (Literal V) × β) (hq : q ∈ dtLeaves (t.bind f)) :
    ∃ a, ∃ q' ∈ dtLeaves (f a), q'.2 = q.2 := by
  induction t generalizing q with
  | leaf a => exact ⟨a, q, hq, rfl⟩
  | node w l r ihl ihr =>
    simp only [DecisionTree.bind, dtLeaves_node, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q1, hq1, rfl⟩ | ⟨q1, hq1, rfl⟩
    · exact ihl q1 hq1
    · exact ihr q1 hq1

private theorem dtLeaves_map_snd {V α β : Type*} (t : DecisionTree V α) (g : α → β)
    (q : List (Literal V) × β) (hq : q ∈ dtLeaves (t.map g)) :
    ∃ a, g a = q.2 := by
  induction t generalizing q with
  | leaf a =>
    simp only [DecisionTree.map, dtLeaves_leaf, List.mem_singleton] at hq
    subst hq; exact ⟨a, rfl⟩
  | node w l r ihl ihr =>
    simp only [DecisionTree.map, dtLeaves_node, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q1, hq1, rfl⟩ | ⟨q1, hq1, rfl⟩
    · exact ihl q1 hq1
    · exact ihr q1 hq1

public theorem mem_dtLeaves_eolNodeTree_snd {V O : Type*} {L : ℕ}
    (succ pred : Fin L → DecisionTree V (Fin L)) (sol : Fin L → DecisionTree V O)
    (v : Fin L) (p : List (Literal V) × (ℤ × Option O))
    (hp : p ∈ dtLeaves (eolNodeTree succ pred sol v)) :
    (p.2.1 = 0 ∧ p.2.2 = none) ∨ (p.2.1 = 1 ∧ p.2.2.isSome) ∨ (p.2.1 = -1 ∧ p.2.2.isSome) := by
  unfold eolNodeTree at hp
  rcases dtLeaves_bind_snd _ _ p hp with ⟨u, q1, hq1, heq1⟩
  rcases dtLeaves_bind_snd _ _ q1 hq1 with ⟨w, q2, hq2, heq2⟩
  rcases dtLeaves_bind_snd _ _ q2 hq2 with ⟨pu, q3, hq3, heq3⟩
  rcases dtLeaves_bind_snd _ _ q3 hq3 with ⟨sw, q4, hq4, heq4⟩
  have hq4_eq : q4.2 = p.2 := heq4.trans (heq3.trans (heq2.trans heq1))
  dsimp only at hq4
  by_cases hv0 : v.val = 0
  · by_cases ho : u.val ≠ 0 ∧ pu = v
    · have hho := decide_eq_true ho
      simp only [hv0, hho, ↓reduceIte, dtLeaves_leaf, List.mem_singleton] at hq4
      rw [hq4] at hq4_eq; left; rw [← hq4_eq]; exact ⟨rfl, rfl⟩
    · have hho := decide_eq_false ho
      simp only [hv0, hho, ↓reduceIte, Bool.false_eq_true, one_ne_zero] at hq4
      rcases dtLeaves_map_snd _ _ q4 hq4 with ⟨o, ho'⟩
      rw [← ho'] at hq4_eq; right; left; rw [← hq4_eq]; exact ⟨rfl, rfl⟩
  · by_cases hi : v.val ≠ 0 ∧ sw = v
    · have hhi := decide_eq_true hi
      by_cases ho : u.val ≠ 0 ∧ pu = v
      · have hho := decide_eq_true ho
        simp only [hv0, hhi, hho, ↓reduceIte, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, dtLeaves_leaf, List.mem_singleton] at hq4
        rw [hq4] at hq4_eq; left; rw [← hq4_eq]; exact ⟨rfl, rfl⟩
      · have hho := decide_eq_false ho
        simp only [hv0, hhi, hho, ↓reduceIte, Bool.not_false, Bool.and_self, one_ne_zero] at hq4
        rcases dtLeaves_map_snd _ _ q4 hq4 with ⟨o, ho'⟩
        rw [← ho'] at hq4_eq; right; left; rw [← hq4_eq]; exact ⟨rfl, rfl⟩
    · have hhi := decide_eq_false hi
      by_cases ho : u.val ≠ 0 ∧ pu = v
      · have hho := decide_eq_true ho
        simp only [hv0, hhi, hho, ↓reduceIte, Bool.not_false, Bool.and_self, Bool.false_and,
          Bool.false_eq_true, neg_eq_zero, one_ne_zero] at hq4
        rcases dtLeaves_map_snd _ _ q4 hq4 with ⟨o, ho'⟩
        rw [← ho'] at hq4_eq; right; right; rw [← hq4_eq]; exact ⟨rfl, rfl⟩
      · have hho := decide_eq_false ho
        simp only [hv0, hhi, hho, ↓reduceIte, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, dtLeaves_leaf, List.mem_singleton] at hq4
        rw [hq4] at hq4_eq; left; rw [← hq4_eq]; exact ⟨rfl, rfl⟩

/-- **Lemma 4 (`lem:ppad-unary-ns`, `main.tex:994-1033`)**: Every depth-`d` `EoL_L` pointer
formulation of `S(φ)` yields a unary Nullstellensatz refutation of `φ` of degree `≤ 5 * d` and
size `≤ 1 + L * 2 ^ (10 * d)`. -/
public theorem lemma_ppad_to_unary_ns {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) {L d : ℕ} [NeZero L]
    (F : LinePtrFormulation (searchProblemOfCNF φ hφ) L true) (hd : F.HasDepth d) :
    ∃ π : UnaryNSRefutation φ, π.degree ≤ 5 * d ∧ π.size ≤ 1 + L * 2 ^ (10 * d) := by
  classical
  -- For each node `v` and leaf `(path, (bal, some idx))` of `eolNodeTree`, factor `path` by `φ.get
  -- idx`.
  let T (v : Fin L) := eolNodeTree F.succ F.pred F.sol v
  have hT_depth : ∀ v, (T v).depth ≤ 5 * d := fun v =>
    depth_eolNodeTree_le F.succ F.pred F.sol hd.1 hd.2.1 hd.2.2 v
  have hT_correct : ∀ (v : Fin L) (x : V → Bool) (bal : ℤ) (idx : Fin φ.length),
      (T v).eval x = (bal, some idx) → (φ.get idx).eval x = false := by
    intro v x bal idx hev
    let y : LineVar L → Bool := fun
      | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
      | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t
    have hsucc : ∀ u, lineSucc y u = (F.succ u).eval x := fun u => by
      simp only [lineSucc_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F.succ u).eval x).val < 2 ^ finBits L :=
        lt_of_lt_of_le ((F.succ u).eval x).isLt (le_two_pow_finBits L)
      simp [y, decodeNat_bitOfNat hlt, ((F.succ u).eval x).isLt]
    have hpred : ∀ u, linePred y u = (F.pred u).eval x := fun u => by
      simp only [linePred_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F.pred u).eval x).val < 2 ^ finBits L :=
        lt_of_lt_of_le ((F.pred u).eval x).isLt (le_two_pow_finBits L)
      simp [y, decodeNat_bitOfNat hlt, ((F.pred u).eval x).isLt]
    dsimp only [T] at hev
    rw [eval_eolNodeTree_eq] at hev
    have hsol_and_rel : eolRel y v ∧ (F.sol v).eval x = idx := by
      simp only [eolRel_iff, solRel_iff, lineProperSink_iff, lineProperSource_iff, lineHasOut_iff,
        lineHasIn_iff]
      simp only [hsucc, hpred]
      dsimp only at hev
      by_cases hv0 : v.val = 0
      · by_cases ho : ((F.succ v).eval x).val ≠ 0 ∧ (F.pred ((F.succ v).eval x)).eval x = v
        · have hho := iff_true_intro ho
          simp only [hho] at hev; simp [hv0] at hev
        · have hho := iff_false_intro ho
          simp only [hho] at hev
          exact ⟨Or.inl (Or.inl ⟨hv0, ho⟩), by simpa [hv0] using congrArg Prod.snd hev⟩
      · by_cases hi : v.val ≠ 0 ∧ (F.succ ((F.pred v).eval x)).eval x = v
        · have hhi := iff_true_intro hi
          by_cases ho : ((F.succ v).eval x).val ≠ 0 ∧ (F.pred ((F.succ v).eval x)).eval x = v
          · have hho := iff_true_intro ho
            simp only [hhi, hho] at hev; simp [hv0] at hev
          · have hho := iff_false_intro ho
            simp only [hhi, hho] at hev
            exact ⟨Or.inl (Or.inr ⟨hv0, hi, ho⟩), by simpa [hv0] using congrArg Prod.snd hev⟩
        · have hhi := iff_false_intro hi
          by_cases ho : ((F.succ v).eval x).val ≠ 0 ∧ (F.pred ((F.succ v).eval x)).eval x = v
          · have hho := iff_true_intro ho
            simp only [hhi, hho] at hev
            exact ⟨Or.inr ⟨hv0, hi, ho⟩, by simpa [hv0] using congrArg Prod.snd hev⟩
          · have hho := iff_false_intro ho
            simp only [hhi, hho] at hev; simp [hv0] at hev
    have hrel_y :
        (if true then eolRel (fun
            | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
            | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t) v
         else solRel y v) := by
      rw [ite_eq_left rfl]
      have hy_eq : (fun
          | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
          | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t) = y := by
        funext ⟨b, u, t⟩; cases b <;> rfl
      rw [hy_eq]
      exact hsol_and_rel.1
    have hsol := F.correct x v hrel_y
    rw [hsol_and_rel.2] at hsol
    exact hsol
  -- Factor every leaf of `T v` into `(idx, signedMultiplier)`.
  let leafPoly (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length)))
      (idx : Fin φ.length) : MLPoly V ℤ :=
    if h : p ∈ dtLeaves (T v) ∧ p.2.2 = some idx ∧ termML (R := ℤ) p.1 ≠ 0 then
      have himp : ∀ x : V → Bool, (∀ l ∈ p.1, Literal.eval x l = true) →
          (φ.get idx).eval x = false := fun x hsat => by
        have hev := dtLeaves_eval_eq_of_sat (T v) h.1 hsat
        exact hT_correct v x p.2.1 idx (by rw [hev]; exact Prod.ext rfl h.2.1)
      have hex : ∃ rem : List (Literal V),
          mulML (termML (R := ℤ) rem) (clauseNegML (R := ℤ) (φ.get idx)) = termML (R := ℤ) p.1 ∧
          rem.length + (φ.get idx).length ≤ p.1.length :=
        (factor_termML_by_clause (R :=
          ℤ) p.1 (φ.get idx) (hnd _ (List.get_mem _ _)) himp).resolve_left
          h.2.2
      (p.2.1) • termML (Classical.choose hex)
    else 0
  have hleaf_mul : ∀ (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length))),
      p ∈ dtLeaves (T v) →
      (∑ idx : Fin φ.length, mulML (leafPoly v p idx) (clauseNegML (φ.get idx))) =
        (p.2.1) • termML p.1 := by
    intro v p hp
    cases hopt : p.2.2 with
    | none =>
      have hbal0 : p.2.1 = 0 := by
        rcases mem_dtLeaves_eolNodeTree_snd F.succ F.pred F.sol v p hp with
          ⟨h0, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
        · exact h0
        · simp [hopt] at hs
        · simp [hopt] at hs
      rw [hbal0, zero_smul]
      refine Finset.sum_eq_zero fun idx _ => ?_
      simp [leafPoly, hopt, mulML_zero_left]
    | some idx₀ =>
      rw [Finset.sum_eq_single idx₀]
      · by_cases h0 : termML (R := ℤ) p.1 = 0
        · simp [leafPoly, h0, mulML_zero_left]
        · have hcond : p ∈ dtLeaves (T v) ∧ p.2.2 = some idx₀ ∧ termML (R := ℤ) p.1 ≠ 0 :=
            ⟨hp, hopt, h0⟩
          have himp : ∀ x : V → Bool, (∀ l ∈ p.1, Literal.eval x l = true) →
              (φ.get idx₀).eval x = false := fun x hsat => by
            have hev := dtLeaves_eval_eq_of_sat (T v) hcond.1 hsat
            exact hT_correct v x p.2.1 idx₀ (by rw [hev]; exact Prod.ext rfl hcond.2.1)
          have hfac :=
            (factor_termML_by_clause (R := ℤ) p.1 (φ.get idx₀)
              (hnd _ (List.get_mem _ _)) himp).resolve_left hcond.2.2
          have hlp : leafPoly v p idx₀ = (p.2.1) • termML (Classical.choose hfac) := by
            dsimp only [leafPoly]; exact dite_eq_left hcond
          rw [hlp, mulML_smul_left, (Classical.choose_spec hfac).1]
      · intro idx _ hne
        have hnot : ¬ (p ∈ dtLeaves (T v) ∧ p.2.2 = some idx ∧ termML (R := ℤ) p.1 ≠ 0) := by
          intro h; rw [hopt] at h; exact hne (Option.some.inj h.2.1.symm)
        simp [leafPoly, hnot, mulML_zero_left]
      · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
  have hleaf_bal_abs : ∀ (v : Fin L) (p : List (Literal V) × (ℤ × Option (Fin φ.length))),
      p ∈ dtLeaves (T v) → p.2.1.natAbs ≤ 1 := by
    intro v p hp
    rcases mem_dtLeaves_eolNodeTree_snd F.succ F.pred F.sol v p hp with
      ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨hm1, _⟩
    · simp [h0]
    · simp [h1]
    · simp [hm1]
  let poly : Fin φ.length → MLPoly V ℤ := fun idx =>
    ∑ v : Fin L, ((dtLeaves (T v)).map fun p => leafPoly v p idx).sum
  have hrefutes : (∑ idx : Fin φ.length, mulML (poly idx) (clauseNegML (φ.get idx))) =
      Finsupp.single ∅ 1 := by
    apply eq_of_evalML_eq; intro x
    rw [evalML_single]
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, one_mul]
    have hsum_eq :
        (∑ idx : Fin φ.length, mulML (poly idx) (clauseNegML (φ.get idx))) =
        ∑ v : Fin L, ((dtLeaves (T v)).map fun p => (p.2.1) • termML p.1).sum := by
      simp only [poly, mulML_finset_sum_left]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [mulML_list_sum_left]
      have hcomm : ∀ L' : List (List (Literal V) × (ℤ × Option (Fin φ.length))),
          (∀ p ∈ L', p ∈ dtLeaves (T v)) →
          (∑ idx : Fin φ.length,
            (L'.map fun p => mulML (leafPoly v p idx) (clauseNegML (φ.get idx))).sum) =
          (L'.map fun p => (p.2.1) • termML p.1).sum := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [hleaf_mul v p (hL' p List.mem_cons_self),
            ih fun q hq => hL' q (List.mem_cons_of_mem p hq)]
      simpa only [List.map_map, Function.comp_def] using hcomm (dtLeaves (T v)) (fun _ h => h)
    rw [hsum_eq, evalML_sum]
    have hev : ∀ v : Fin L,
        evalML ((dtLeaves (T v)).map fun p => (p.2.1) • termML p.1).sum x = ((T v).eval x).1 :=
      fun v => evalML_dtLeaves_sum (T v) Prod.fst x
    simp_rw [hev]
    exact sum_eolNodeTree_fst F.succ F.pred F.sol x
  have hleaf_deg : ∀ (idx : Fin φ.length) (v : Fin L)
      (p : List (Literal V) × (ℤ × Option (Fin φ.length))),
      leafPoly v p idx ≠ 0 →
      (φ.get idx).length ≤ 5 * d ∧ degML (leafPoly v p idx) ≤ 5 * d - (φ.get idx).length := by
    intro idx v p hne
    dsimp only [leafPoly] at hne ⊢
    split_ifs at hne ⊢ with hc
    · set hfac := (factor_termML_by_clause (R := ℤ) p.1 (φ.get idx)
        (hnd _ (List.get_mem _ _))
        (fun x hsat => hT_correct v x p.2.1 idx
          (by rw [dtLeaves_eval_eq_of_sat (T v) hc.1 hsat]
              exact Prod.ext rfl hc.2.1))).resolve_left
        hc.2.2
      have hspec := (Classical.choose_spec hfac).2
      have hplen := dtLeaves_path_length_le (T v) hc.1
      have hTd := hT_depth v
      refine ⟨by omega, le_trans (degML_smul_le _ _) (le_trans (degML_termML_le _) (by omega))⟩
    · exact absurd rfl hne
  refine ⟨⟨poly, hrefutes⟩, ?_, ?_⟩
  · -- Degree ≤ `5 * d`
    simp only [UnaryNSRefutation.degree_eq_sup]
    rw [Finset.sup_le_iff]
    intro idx _
    split_ifs with h0
    · exact Nat.zero_le _
    · have hex_ne : ∃ v : Fin L, ∃ p ∈ dtLeaves (T v), leafPoly v p idx ≠ 0 := by
        by_contra hall; push Not at hall
        apply h0
        dsimp only [poly]
        refine Finset.sum_eq_zero fun v _ => List.sum_eq_zero fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        exact hall v p hp
      rcases hex_ne with ⟨v₀, p₀, _, hp₀⟩
      have hcl_le : (φ.get idx).length ≤ 5 * d := (hleaf_deg idx v₀ p₀ hp₀).1
      have hdeg_le : degML (poly idx) ≤ 5 * d - (φ.get idx).length := by
        refine degML_finset_sum_le Finset.univ _ _ fun v _ => degML_list_sum_le _ _ fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
        by_cases hp0 : leafPoly v p idx = 0
        · simp [hp0, degML_eq_sup]
        · exact (hleaf_deg idx v p hp0).2
      omega
  · -- Size ≤ `1 + L * 2 ^ (10 * d)`
    simp only [UnaryNSRefutation.size_eq_add_sum]
    have hnorm_sum :
        (∑ idx : Fin φ.length, unaryNormML (mulML (poly idx) (clauseNegML (φ.get idx)))) ≤
        L * 2 ^ (10 * d) := by
      have h1 : ∀ idx : Fin φ.length,
          unaryNormML (mulML (poly idx) (clauseNegML (φ.get idx))) ≤
          ∑ v : Fin L, ((dtLeaves (T v)).map fun p =>
            unaryNormML (mulML (leafPoly v p idx) (clauseNegML (φ.get idx)))).sum := by
        intro idx
        simp only [poly, mulML_finset_sum_left]
        refine le_trans (unaryNormML_finset_sum_le _ _) (Finset.sum_le_sum fun v _ => ?_)
        rw [mulML_list_sum_left]
        refine le_trans (unaryNormML_list_sum_le _) ?_
        simpa only [List.map_map, Function.comp_def] using le_rfl
      calc (∑ idx : Fin φ.length, unaryNormML (mulML (poly idx) (clauseNegML (φ.get idx))))
          ≤ ∑ idx : Fin φ.length, ∑ v : Fin L, ((dtLeaves (T v)).map fun p =>
              unaryNormML (mulML (leafPoly v p idx) (clauseNegML (φ.get idx)))).sum :=
            Finset.sum_le_sum fun idx _ => h1 idx
        _ = ∑ v : Fin L, ∑ idx : Fin φ.length, ((dtLeaves (T v)).map fun p =>
              unaryNormML (mulML (leafPoly v p idx) (clauseNegML (φ.get idx)))).sum :=
            Finset.sum_comm
        _ ≤ ∑ _v : Fin L, 2 ^ (10 * d) := Finset.sum_le_sum fun v _ => by
            have hswap : ∀ L' : List (List (Literal V) × (ℤ × Option (Fin φ.length))),
                (∀ p ∈ L', p ∈ dtLeaves (T v)) →
                (∑ idx : Fin φ.length, (L'.map fun p =>
                  unaryNormML (mulML (leafPoly v p idx) (clauseNegML (φ.get idx)))).sum) ≤
                L'.length * 2 ^ (5 * d) := by
              intro L' hL'
              induction L' with
              | nil => simp
              | cons p tl ih =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
                have hih := ih fun q hq => hL' q (List.mem_cons_of_mem p hq)
                have hp_mem := hL' p List.mem_cons_self
                have hp_bound :
                    (∑ idx : Fin φ.length,
                      unaryNormML (mulML (leafPoly v p idx) (clauseNegML (φ.get idx)))) ≤
                    2 ^ (5 * d) := by
                  cases hopt : p.2.2 with
                  | none =>
                    have : ∀ idx, leafPoly v p idx = 0 := fun idx => by simp [leafPoly, hopt]
                    simp [this, mulML_zero_left, unaryNormML_zero]
                  | some idx₀ =>
                    rw [Finset.sum_eq_single idx₀]
                    · by_cases h0 : termML (R := ℤ) p.1 = 0
                      · simp [leafPoly, h0, mulML_zero_left, unaryNormML_zero]
                      · have hcond : p ∈ dtLeaves (T v) ∧ p.2.2 = some idx₀ ∧
                            termML (R := ℤ) p.1 ≠ 0 := ⟨hp_mem, hopt, h0⟩
                        have himp : ∀ x : V → Bool, (∀ l ∈ p.1, Literal.eval x l = true) →
                            (φ.get idx₀).eval x = false := fun x hsat => by
                          have hev := dtLeaves_eval_eq_of_sat (T v) hcond.1 hsat
                          exact hT_correct v x p.2.1 idx₀
                            (by rw [hev]; exact Prod.ext rfl hcond.2.1)
                        have hfac :=
                          (factor_termML_by_clause (R := ℤ) p.1 (φ.get idx₀)
                            (hnd _ (List.get_mem _ _)) himp).resolve_left hcond.2.2
                        have hlp :
                            leafPoly v p idx₀ = (p.2.1) • termML (Classical.choose hfac) := by
                          dsimp only [leafPoly]; exact dite_eq_left hcond
                        rw [hlp, mulML_smul_left, (Classical.choose_spec hfac).1, unaryNormML_smul]
                        have hbal1 := hleaf_bal_abs v p hp_mem
                        have htn := unaryNormML_termML_le p.1
                        have hpl := dtLeaves_path_length_le (T v) hp_mem
                        have hTd := hT_depth v
                        have hpow : 2 ^ p.1.length ≤ 2 ^ (5 * d) :=
                          Nat.pow_le_pow_right (by decide) (le_trans hpl hTd)
                        calc p.2.1.natAbs * unaryNormML (termML p.1)
                            ≤ 1 * 2 ^ (5 * d) := Nat.mul_le_mul hbal1 (le_trans htn hpow)
                          _ = 2 ^ (5 * d) := one_mul _
                    · intro idx _ hne
                      have hnot : ¬ (p ∈ dtLeaves (T v) ∧ p.2.2 = some idx ∧
                          termML (R := ℤ) p.1 ≠ 0) := by
                        intro h; rw [hopt] at h; exact hne (Option.some.inj h.2.1.symm)
                      simp [leafPoly, hnot, mulML_zero_left, unaryNormML_zero]
                    · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
                have : (tl.length + 1) * 2 ^ (5 * d) = 2 ^ (5 * d) + tl.length * 2 ^ (5 * d) := by
                  ring
                omega
            have hsw := hswap (dtLeaves (T v)) (fun _ h => h)
            have hlen : (dtLeaves (T v)).length ≤ 2 ^ (5 * d) :=
              le_trans (dtLeaves_length_le (T v)) (Nat.pow_le_pow_right (by decide) (hT_depth v))
            calc _ ≤ (dtLeaves (T v)).length * 2 ^ (5 * d) := hsw
              _ ≤ 2 ^ (5 * d) * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hlen
              _ = 2 ^ (10 * d) := by rw [← pow_add]; congr 1; omega
        _ = L * 2 ^ (10 * d) := by simp
    omega


public theorem lemma_unary_ns_to_ppad {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (π : UnaryNSRefutation φ) :
    have : NeZero π.size := ⟨by simp only [UnaryNSRefutation.size_eq_add_sum]; omega⟩
    ∃ F : LinePtrFormulation (searchProblemOfCNF φ hφ) π.size true,
      F.HasDepth (2 * π.degree) := by
  classical
  have : NeZero π.size := ⟨by simp only [UnaryNSRefutation.size_eq_add_sum]; omega⟩
  let P : Fin φ.length → MLPoly V ℤ := fun i => mulML (π.poly i) (clauseNegML (φ.get i))
  let W : Fin φ.length → Finset V := fun i => ((φ.get i).map Prod.fst).toFinset
  have hdeg : ∀ i : Fin φ.length, ∀ S ∈ (P i).support, (W i ∪ S).card ≤ 2 * π.degree := by
    intro i S hS
    have hpi_ne : π.poly i ≠ 0 := by
      intro h0; simp [P, h0, mulML_zero_left] at hS
    have hdeg_i : degML (π.poly i) + (φ.get i).length ≤ π.degree := by
      have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
        if π.poly j = 0 then 0 else degML (π.poly j) + (φ.get j).length) (Finset.mem_univ i)
      simpa [UnaryNSRefutation.degree_eq_sup, hpi_ne] using hsup
    have hW : (W i).card ≤ (φ.get i).length :=
      le_trans (List.toFinset_card_le _) (by simp)
    have hS_le : S.card ≤ π.degree := by
      have h1 : S.card ≤ degML (P i) := degML_le_iff.mp le_rfl S hS
      dsimp only [P] at h1
      have h2 := degML_mulML_le (π.poly i) (clauseNegML (R := ℤ) (φ.get i))
      have h3 := degML_clauseNegML_le (R := ℤ) (φ.get i)
      omega
    calc (W i ∪ S).card ≤ (W i).card + S.card := Finset.card_union_le _ _
      _ ≤ 2 * π.degree := by omega
  have hgroup : ∀ (i : Fin φ.length) (α : W i → Bool),
      (∀ x : V → Bool, (∀ v : W i, x v.1 = α v) → (searchProblemOfCNF φ hφ).rel x i) ∨
      (restrictML (P i) (W i) α = 0) ∨
      (true = false ∧ (∀ S ∈ (P i).support, S ⊆ W i) ∧ restrictML (P i) (W i) α ∅ ≤ 0) := by
    intro i α
    let x₀ := patchAssign (W i) α (fun _ => false)
    by_cases hsat : (φ.get i).eval x₀ = true
    · right; left
      apply eq_of_evalML_eq; intro y
      rw [evalML_restrictML, evalML_zero]
      dsimp only [P]
      rw [evalML_mulML, evalML_clauseNegML]
      have heq : (φ.get i).eval (patchAssign (W i) α y) = true := by
        rw [Clause.eval_eq_true_iff] at hsat ⊢
        rcases hsat with ⟨l, hl, hxl⟩
        have hlW : l.1 ∈ W i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        exact ⟨l, hl, by simpa [x₀, patchAssign_apply, hlW] using hxl⟩
      rw [heq]; simp
    · left
      intro x hx
      simp only [Bool.not_eq_true] at hsat
      change (φ.get i).eval x = false
      rw [← hsat]
      apply Bool.eq_iff_iff.mpr
      simp only [Clause.eval_eq_true_iff]
      constructor <;> rintro ⟨l, hl, hxl⟩ <;>
        have hlW : l.1 ∈ W i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
      · exact ⟨l, hl, by simpa [x₀, patchAssign_apply, hlW, hx ⟨l.1, hlW⟩] using hxl⟩
      · exact ⟨l, hl, by simpa [x₀, patchAssign_apply, hlW, hx ⟨l.1, hlW⟩] using hxl⟩
  exact linePtrFormulation_of_signed_decomp P π.refutes W id (2 * π.degree) true hdeg hgroup

/-- **Theorem (`thm:unaryns-ppad`, `main.tex:973-982`)**: Exact linear equivalence
`PPAD^{dt}(S(φ)) = Θ(uNS(φ))` between unary Nullstellensatz and pointer-level `EoL` formulations
of any unsatisfiable CNF `φ` (with duplicate-free clauses). -/
public theorem theorem_unaryns_ppad {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) :
    ppadPtrComplexity (searchProblemOfCNF φ hφ) ≤ 2 * uNSComplexity φ ∧
    uNSComplexity φ ≤ 16 * ppadPtrComplexity (searchProblemOfCNF φ hφ) + 2 := by
  classical
  have hppad_nonemp :
      { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
        (F : LinePtrFormulation (searchProblemOfCNF φ hφ) L true),
        F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
    let vars : List V := (φ.flatMap fun c => c.map Prod.fst).dedup
    let F0 : LinePtrFormulation (searchProblemOfCNF φ hφ) 1 true := {
      succ := fun _ => DecisionTree.leaf 0
      pred := fun _ => DecisionTree.leaf 0
      sol := fun _ => DecisionTree.queryAll
        (fun x => Classical.choose ((searchProblemOfCNF φ hφ).total x))
        vars (fun _ => false)
      correct := fun x _ _ => by
        let x' : V → Bool := fun v => if v ∈ vars then x v else false
        have hspec : (φ.get (Classical.choose ((searchProblemOfCNF φ hφ).total x'))).eval x' =
            false := Classical.choose_spec ((searchProblemOfCNF φ hφ).total x')
        rw [DecisionTree.eval_queryAll]
        change (φ.get (Classical.choose ((searchProblemOfCNF φ hφ).total x'))).eval x = false
        rw [← hspec]
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        have hcφ := List.get_mem φ (Classical.choose ((searchProblemOfCNF φ hφ).total x'))
        constructor <;> rintro ⟨l, hl, hxl⟩ <;>
          have hlV : l.1 ∈ vars := List.mem_dedup.mpr
            (List.mem_flatMap.mpr ⟨_, hcφ, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
        · exact ⟨l, hl, by simpa [x', hlV] using hxl⟩
        · exact ⟨l, hl, by simpa [x', hlV] using hxl⟩
    }
    exact ⟨Nat.clog 2 1 + vars.length, 1, inferInstance, vars.length, F0,
      ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
       fun _ => by simp [F0, DecisionTree.depth_leaf],
       fun _ => DecisionTree.depth_queryAll_le _ _ _⟩, le_rfl⟩
  have huNS_nonemp :
      { c : ℕ | ∃ π : UnaryNSRefutation φ, Nat.clog 2 π.size + π.degree ≤ c }.Nonempty := by
    rcases hppad_nonemp with ⟨_, L, hL, d, F, hd, _⟩
    obtain ⟨π, _, _⟩ := lemma_ppad_to_unary_ns hφ hnd F hd
    exact ⟨Nat.clog 2 π.size + π.degree, π, le_rfl⟩
  constructor
  · rcases Nat.sInf_mem huNS_nonemp with ⟨π, hπ⟩
    have : NeZero π.size := ⟨by simp only [UnaryNSRefutation.size_eq_add_sum]; omega⟩
    obtain ⟨F, hF⟩ := lemma_unary_ns_to_ppad hφ π
    have hle : ppadPtrComplexity (searchProblemOfCNF φ hφ) ≤ Nat.clog 2 π.size + 2 * π.degree :=
      Nat.sInf_le ⟨π.size, inferInstance, 2 * π.degree, F, hF, le_rfl⟩
    change Nat.clog 2 π.size + π.degree ≤ uNSComplexity φ at hπ
    omega
  · rcases Nat.sInf_mem hppad_nonemp with ⟨L, hL, d, F, hd, hF⟩
    obtain ⟨π, hdeg, hsize⟩ := lemma_ppad_to_unary_ns hφ hnd F hd
    have hclog : Nat.clog 2 π.size ≤ Nat.clog 2 L + 10 * d + 2 := by
      have h1 : π.size ≤ 2 ^ (Nat.clog 2 L + 10 * d + 2) := by
        have hLle : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by decide) L
        have hpow : 1 + L * 2 ^ (10 * d) ≤ 2 * (2 ^ Nat.clog 2 L * 2 ^ (10 * d)) := by
          have hpos : 1 ≤ 2 ^ Nat.clog 2 L * 2 ^ (10 * d) :=
            Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
          have : L * 2 ^ (10 * d) ≤ 2 ^ Nat.clog 2 L * 2 ^ (10 * d) :=
            Nat.mul_le_mul_right _ hLle
          omega
        calc π.size ≤ 1 + L * 2 ^ (10 * d) := hsize
          _ ≤ 2 * (2 ^ Nat.clog 2 L * 2 ^ (10 * d)) := hpow
          _ ≤ 2 ^ (Nat.clog 2 L + 10 * d + 2) := by
            rw [pow_add, pow_add]
            nlinarith [Nat.two_pow_pos (Nat.clog 2 L), Nat.two_pow_pos (10 * d)]
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr h1
    have hle : uNSComplexity φ ≤ Nat.clog 2 π.size + π.degree :=
      Nat.sInf_le ⟨π, le_rfl⟩
    change Nat.clog 2 L + d ≤ ppadPtrComplexity (searchProblemOfCNF φ hφ) at hF
    omega

/-- **Corollary (`main.tex:983-985`)**: For any sequence `φ_n` of `poly(log n)`-width unsatisfiable
CNFs (with duplicate-free clauses), `S(φ_n) ∈ PPAD^{dt}` iff `uNS(φ_n) = poly(log n)`. -/
public theorem corollary_unaryns_ppad {N : ℕ → ℕ} (φ : ∀ n, CNF (Fin (N n)))
    (hφ : ∀ n, ¬ (φ n).Satisfiable) (hnd : ∀ n, ∀ c ∈ φ n, c.Nodup)
    (hwidth : IsPolyLogIn N (fun n => maxClauseWidth (φ n))) :
    let R : QuerySearchProblemSeq := {
      inputLen := N
      Output := fun n => Fin (φ n).length
      problem := fun n => searchProblemOfCNF (φ n) (hφ n)
    }
    PPADdt R ↔ IsPolyLogIn N (fun n => uNSComplexity (φ n)) := by
  intro R
  have htfnp : InTFNPdt R := by
    rcases hwidth with ⟨C, k, hC⟩
    refine ⟨C, k, fun n idx => ?_⟩
    -- Verifier tree for clause `φ n |>.get idx` queries all literals of the clause.
    let c := (φ n).get idx
    let T : DecisionTree (Fin (N n)) Bool :=
      DecisionTree.queryAll (fun x => !c.eval x) (c.map Prod.fst).dedup (fun _ => false)
    refine ⟨T, ?_, fun x => ?_⟩
    · refine le_trans (DecisionTree.depth_queryAll_le _ _ _) ?_
      have hlen : ((c.map Prod.fst).dedup).length ≤ c.width := by
        have hsub : ((c.map Prod.fst).dedup).toFinset ⊆ c.toFinset.image Prod.fst := by
          intro v hv; simp only [List.mem_toFinset, List.mem_dedup, List.mem_map] at hv
          rcases hv with ⟨l, hl, rfl⟩
          exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
        calc ((c.map Prod.fst).dedup).length = ((c.map Prod.fst).dedup).toFinset.card :=
              (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
          _ ≤ (c.toFinset.image Prod.fst).card := Finset.card_le_card hsub
          _ ≤ c.toFinset.card := Finset.card_image_le
      have hmax : ∀ (L : List (Clause (Fin (N n)))), ∀ cl ∈ L, cl.width ≤ maxClauseWidth L := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih =>
          intro cl hcl
          simp only [maxClauseWidth_eq_foldr, List.foldr_cons]
          rcases List.mem_cons.mp hcl with rfl | hcl
          · exact le_max_left _ _
          · exact le_trans (ih cl hcl) (le_max_right _ _)
      exact le_trans hlen (le_trans (hmax (φ n) c (List.get_mem _ _)) (hC n))
    · simp only [T, DecisionTree.eval_queryAll, Bool.not_eq_true']
      have heq : c.eval (fun v => if v ∈ (c.map Prod.fst).dedup then x v else false) =
        c.eval x := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        constructor <;> rintro ⟨l, hl, hxl⟩ <;>
          have hmem : l.1 ∈ (c.map Prod.fst).dedup :=
            List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        · exact ⟨l, hl, by simpa [hmem] using hxl⟩
        · exact ⟨l, hl, by simpa [hmem] using hxl⟩
      rw [heq]; rfl
  constructor
  · rintro ⟨_, C, k, hC⟩
    -- From bit-level `eolSeq` formulation of complexity `c`, get pointer formulation of complexity
    -- `≤ c^2 + c`.
    refine ⟨16 * (2 * C * C + 4 * C + 2), 2 * k + 1, fun n => ?_⟩
    obtain ⟨m, F, hFc⟩ := exists_formulation_of_dtComplexity_le (hC n)
    let L := m + 1
    let Fbit : Formulation (R.problem n) (eolProblem L) :=
      F.comp ((eolProblem L).ofReindexFormulation (Fintype.equivFin (LineVar L)).symm)
    have hFbit_d : Fbit.HasDepth (2 * F.depth) := by
      have h1 : F.HasDepth F.depth := F.depth_le_iff.mp le_rfl
      have h2 :
          ((eolProblem L).ofReindexFormulation (Fintype.equivFin (LineVar L)).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
          DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
      simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
    let Fptr := ofEoLFormulation Fbit
    have hFptr_d := ofEoLFormulation_hasDepth Fbit hFbit_d
    have hlogL : Nat.clog 2 L ≤ F.complexity := by
      by_cases hL1 : L ≤ 1
      · have : L = 1 := by omega
        simp [this]
      · have hcard_line : L ≤ Fintype.card (LineVar L) := by
          simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
          have hfb : 1 ≤ finBits L := Nat.clog_pos (by decide) (by omega)
          nlinarith
        have h1 : Nat.clog 2 L ≤ Nat.clog 2 (Fintype.card (LineVar L)) :=
          Nat.clog_mono_right 2 hcard_line
        have hcard_eq : Fintype.card (Fin (eolSeq.inputLen m)) = Fintype.card (LineVar L) := by
          simp [eolSeq_inputLen, L]
        simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
        rw [hcard_eq] at hFc ⊢
        omega
    have hfb_le : finBits L ≤ F.complexity := hlogL
    have hFd_le : F.depth ≤ F.complexity := by
      simp only [Formulation.complexity_eq_add_depth]; omega
    have hptr_c : ppadPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
        Nat.clog 2 L + max (2 * F.depth) (finBits L * (2 * F.depth)) :=
      Nat.sInf_le ⟨L, inferInstance, _, Fptr, hFptr_d, le_rfl⟩
    have hthm := (theorem_unaryns_ppad (hφ n) (hnd n)).2
    set B := Nat.clog 2 (N n + 2)
    have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
    have hBpow : 1 ≤ B ^ k := Nat.one_le_pow _ _ hB1
    have hFbound : F.complexity ≤ C * B ^ k := hFc
    have hprod : finBits L * (2 * F.depth) ≤ (C * B ^ k) * (2 * (C * B ^ k)) :=
      Nat.mul_le_mul (le_trans hfb_le hFbound) (Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound))
    have hpow_le : B ^ (2 * k) ≤ B ^ (2 * k + 1) :=
      Nat.pow_le_pow_right hB1 (by omega)
    have hpow_k : B ^ k ≤ B ^ (2 * k + 1) :=
      Nat.pow_le_pow_right hB1 (by omega)
    have hpow_1 : 1 ≤ B ^ (2 * k + 1) := Nat.one_le_pow _ _ hB1
    have hsq : (C * B ^ k) * (C * B ^ k) = (C * C) * B ^ (2 * k) := by
      rw [two_mul, pow_add]; ring
    have hmax_le : max (2 * F.depth) (finBits L * (2 * F.depth)) ≤
        (2 * C * C + 2 * C) * B ^ (2 * k + 1) + 1 := by
      apply max_le
      · calc 2 * F.depth ≤ 2 * (C * B ^ k) := Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound)
          _ ≤ (2 * C * C + 2 * C) * B ^ (2 * k + 1) + 1 := by nlinarith
      · calc finBits L * (2 * F.depth) ≤ (C * B ^ k) * (2 * (C * B ^ k)) := hprod
          _ = 2 * ((C * B ^ k) * (C * B ^ k)) := by ring
          _ = 2 * ((C * C) * B ^ (2 * k)) := by rw [hsq]
          _ ≤ 2 * ((C * C) * B ^ (2 * k + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpow_le)
          _ ≤ (2 * C * C + 2 * C) * B ^ (2 * k + 1) + 1 := by nlinarith
    have htotal : Nat.clog 2 L + max (2 * F.depth) (finBits L * (2 * F.depth)) ≤
        (2 * C * C + 3 * C + 1) * B ^ (2 * k + 1) := by
      have h1 : Nat.clog 2 L ≤ C * B ^ (2 * k + 1) :=
        le_trans (le_trans hlogL hFbound) (Nat.mul_le_mul_left _ hpow_k)
      nlinarith
    nlinarith
  · rintro ⟨C, k, hC⟩
    refine ⟨htfnp, 4 * C + 3, k + 1, fun n => ?_⟩
    have hthm := (theorem_unaryns_ppad (hφ n) (hnd n)).1
    have hppad_le : ppadPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
      2 * (C * (Nat.clog 2 (N n + 2)) ^ k) :=
      le_trans hthm (Nat.mul_le_mul_left 2 (hC n))
    have hppad_nonemp :
        { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
          (F : LinePtrFormulation (searchProblemOfCNF (φ n) (hφ n)) L true),
          F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
      let F0 : LinePtrFormulation (searchProblemOfCNF (φ n) (hφ n)) 1 true := {
        succ := fun _ => DecisionTree.leaf 0
        pred := fun _ => DecisionTree.leaf 0
        sol := fun _ => DecisionTree.queryAll
          (fun x => Classical.choose ((searchProblemOfCNF (φ n) (hφ n)).total x))
          Finset.univ.toList (fun _ => false)
        correct := fun x _ _ => by
          have h : (fun v => if v ∈ Finset.univ.toList then x v else false) = x := by
            funext v; simp
          rw [DecisionTree.eval_queryAll, h]
          exact Classical.choose_spec ((searchProblemOfCNF (φ n) (hφ n)).total x)
      }
      exact ⟨Nat.clog 2 1 + N n, 1, inferInstance, N n, F0,
        ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
         fun _ => by simp [F0, DecisionTree.depth_leaf],
         fun _ => le_trans (DecisionTree.depth_queryAll_le _ _ _) (by simp)⟩, le_rfl⟩
    rcases Nat.sInf_mem hppad_nonemp with ⟨L, hL, d, Fptr, hd, hLd⟩
    have hLd' : Nat.clog 2 L + d ≤ 2 * (C * (Nat.clog 2 (N n + 2)) ^ k) := le_trans hLd hppad_le
    rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨m, rfl⟩
    let Fbit : Formulation (R.problem n) (eolSeq.problem m) :=
      Fptr.toEoLFormulation.comp
        ((eolProblem (m + 1)).toReindexFormulation (Fintype.equivFin (LineVar (m + 1))).symm)
    have hFbit_d : Fbit.HasDepth (2 * d) := by
      have h1 : Fptr.toEoLFormulation.HasDepth d := Fptr.toEoLFormulation_hasDepth hd
      have h2 : ((eolProblem (m + 1)).toReindexFormulation
          (Fintype.equivFin (LineVar (m + 1))).symm).HasDepth 1 :=
        ⟨fun _ => by simp [TotalSearchProblem.toReindexFormulation_f,
          DecisionTree.depth_node, DecisionTree.depth_leaf],
         fun _ => by simp [TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
      change (Fptr.toEoLFormulation.comp
        ((eolProblem (m + 1)).toReindexFormulation
          (Fintype.equivFin (LineVar (m + 1))).symm)).HasDepth (2 * d)
      simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
    have hdt_le : dtComplexity eolSeq (R.problem n) ≤ Fbit.complexity := dtComplexity_le Fbit
    have hclog_var : Nat.clog 2 (Fintype.card (Fin (eolSeq.inputLen m))) ≤
        2 * Nat.clog 2 (m + 1) + 2 := by
      have hcard : Fintype.card (Fin (eolSeq.inputLen m)) = 2 * (m + 1) * finBits (m + 1) := by
        simp [eolSeq_inputLen, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        ring
      rw [hcard]
      have hLle : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
      have hfble : finBits (m + 1) ≤ 2 ^ Nat.clog 2 (m + 1) :=
        le_of_lt Nat.lt_two_pow_self
      have hle : 2 * (m + 1) * finBits (m + 1) ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2) := by
        calc 2 * (m + 1) * finBits (m + 1)
            ≤ 2 * (2 ^ Nat.clog 2 (m + 1)) * (2 ^ Nat.clog 2 (m + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hLle) hfble
          _ ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2) := by
              rw [show 2 * Nat.clog 2 (m + 1) + 2 =
                  Nat.clog 2 (m + 1) + Nat.clog 2 (m + 1) + 2 by omega, pow_add, pow_add]
              nlinarith [Nat.two_pow_pos (Nat.clog 2 (m + 1))]
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    have hFbit_c : Fbit.complexity ≤ 2 * Nat.clog 2 (m + 1) + 2 * d + 2 := by
      simp only [Formulation.complexity_eq_add_depth]
      have hfd := Fbit.depth_le_iff.mpr hFbit_d
      omega
    set B := Nat.clog 2 (N n + 2)
    have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
    have hpow : B ^ k ≤ B ^ (k + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have h1 : 1 ≤ B ^ (k + 1) := Nat.one_le_pow _ _ hB1
    nlinarith


end

end Papers.arxiv_2205_02168
