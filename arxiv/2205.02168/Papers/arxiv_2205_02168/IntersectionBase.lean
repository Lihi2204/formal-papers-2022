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

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SoDReduction
public import Papers.arxiv_2205_02168.SoLReduction
public import Papers.arxiv_2205_02168.SparseSoPL
public import Papers.arxiv_2205_02168.SparseSoPLPullback

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02168.ApproxNS
import Papers.arxiv_2205_02168.CollapseSOPL
import Papers.arxiv_2205_02168.PHPDesign

/-!
# Padding `SoPL_L`, Self-Formulations, Lemma 2, and Theorem 2 (Sections 1.2 & 4.4)

This module proves:
- `soplGridPtrFormulation_pad`: zero-depth-overhead padding of `SoPL_L` pointer formulations to
  any `M ≥ L`.
- Self-formulations `sodCNF_self_formulation`, `solCNF_self_formulation`,
  `soplCNF_self_formulation`, plus `sodCNF_nodup` and `soplCNF_nodup`.
- **Lemma 2 (`lemma_fns_lb_sopl`, `main.tex:811-835`)**: characteristic-independent
  `Ω(n^{1/6} / log n)` `K`-Nullstellensatz degree lower bound for `soplCNF n` over every field `K`.
- **Theorem 2 (`theorem_revres_vs_ns`, `main.tex:333-336`)**: constant-width polynomial-size
  `RevRes` refutation vs. `n^{Ω(1)}` `K`-NS degree (any field `K`) and `Ω(√n / log n)`
  `(1/2)`-NS degree (over `ℝ`) on `sparseSoPLCNF n`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## Padding `SoPL_L` to `SoPL_M` (`L ≤ M`) and `GridPtrFormulation → soplCNF` -/

/-- Pad a depth-`d` `SoPL_L` pointer formulation of `R` to any larger grid size `M ≥ L` with zero
depth overhead by extending active bottom-row nodes vertically straight down to row `M - 1`. -/
public theorem soplGridPtrFormulation_pad {ι O : Type*} {R : TotalSearchProblem ι O}
    {L M d : ℕ} [NeZero L] [NeZero M] (hLM : L ≤ M)
    (F : GridPtrFormulation R L false) (hd : F.HasDepth d) :
    ∃ F' : GridPtrFormulation R M false, F'.HasDepth d := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let lastL : Fin L := ⟨L - 1, Nat.sub_lt hLpos zero_lt_one⟩
  let zL : Fin L := ⟨0, hLpos⟩
  let succP (u : Fin M × Fin M) : DecisionTree ι (Option (Fin M)) :=
    if hj : u.2.val < L then
      if hi : u.1.val + 1 < L then
        (F.succ (⟨u.1.val, by omega⟩, ⟨u.2.val, hj⟩)).map
          (Option.map fun k => ⟨k.val, lt_of_lt_of_le k.isLt hLM⟩)
      else
        (F.succ (lastL, ⟨u.2.val, hj⟩)).map fun o => if o.isSome then some u.2 else none
    else DecisionTree.leaf none
  let predP (u : Fin M × Fin M) : DecisionTree ι (Option (Fin M)) :=
    if hj : u.2.val < L then
      if hi : u.1.val < L then
        (F.pred (⟨u.1.val, hi⟩, ⟨u.2.val, hj⟩)).map
          (Option.map fun k => ⟨k.val, lt_of_lt_of_le k.isLt hLM⟩)
      else
        (F.succ (lastL, ⟨u.2.val, hj⟩)).map fun o => if o.isSome then some u.2 else none
    else DecisionTree.leaf none
  let solP (u : Fin M × Fin M) : DecisionTree ι O :=
    if hj : u.2.val < L then
      if hi : u.1.val < L then F.sol (⟨u.1.val, hi⟩, ⟨u.2.val, hj⟩)
      else F.sol (lastL, ⟨u.2.val, hj⟩)
    else F.sol (zL, zL)
  refine ⟨{
    succ := succP
    pred := predP
    sol := solP
    correct := by
      intro x u y hu
      let yF : GridVar L → Bool := fun
        | (false, v, t) => encodeOpt L (ptrBits L) ((F.succ v).eval x) t
        | (true, v, t) => encodeOpt L (ptrBits L) ((F.pred v).eval x) t
      have hFs : ∀ v, gridSucc yF v = (F.succ v).eval x := fun v => by
        simp only [gridSucc_eq_decodeOpt]; dsimp only [yF];
          exact decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
      have hFp : ∀ v, gridPred yF v = (F.pred v).eval x := fun v => by
        simp only [gridPred_eq_decodeOpt]; dsimp only [yF];
          exact decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
      have hPs : ∀ v, gridSucc y v = (succP v).eval x := fun v => by
        simp only [gridSucc_eq_decodeOpt]; dsimp only [y];
          exact decodeOpt_encodeOpt (lt_two_pow_ptrBits M) _
      have hPp : ∀ v, gridPred y v = (predP v).eval x := fun v => by
        simp only [gridPred_eq_decodeOpt]; dsimp only [y];
          exact decodeOpt_encodeOpt (lt_two_pow_ptrBits M) _
      have hsolF : ∀ v, soplRel yF v → R.rel x ((F.sol v).eval x) := fun v hv => by
        refine F.correct x v ?_
        change soplRel _ v
        convert hv using 1
        funext ⟨b, w, t⟩; cases b <;> rfl
      have hact_iff : ∀ (v : Fin M × Fin M),
          gridActive y v ↔
          ∃ hj : v.2.val < L,
            if hi : v.1.val < L then gridActive yF (⟨v.1.val, hi⟩, ⟨v.2.val, hj⟩)
            else gridActive yF (lastL, ⟨v.2.val, hj⟩) := by
        intro v
        simp only [gridActive_iff]
        by_cases hj : v.2.val < L
        · by_cases hi : v.1.val < L
          · by_cases hi1 : v.1.val + 1 < L
            · have hiM : v.1.val + 1 < M := lt_of_lt_of_le hi1 hLM
              simp only [hiM, hi, hi1, ↓reduceDIte, hPs, hPp, hFs, hFp]
              dsimp only [succP]
              rw [dite_eq_left hj, dite_eq_left hi1, DecisionTree.eval_map]
              constructor
              · rintro ⟨k, hsk, hpk⟩
                cases hs : (F.succ (⟨v.1.val, hi⟩, ⟨v.2.val, hj⟩)).eval x with
                | none => simp [hs] at hsk
                | some k₀ =>
                  simp only [hs, Option.map_some, Option.some.injEq] at hsk
                  subst hsk
                  dsimp only [predP] at hpk
                  rw [dite_eq_left k₀.isLt, dite_eq_left hi1, DecisionTree.eval_map] at hpk
                  cases hp : (F.pred (⟨v.1.val + 1, hi1⟩, k₀)).eval x with
                  | none => simp [hp] at hpk
                  | some a =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hpk
                    have ha : a = ⟨v.2.val, hj⟩ := Fin.ext (by simpa using congrArg Fin.val hpk)
                    subst ha
                    exact ⟨hj, k₀, hs, hp⟩
              · rintro ⟨_, k₀, hs, hp⟩
                refine ⟨⟨k₀.val, lt_of_lt_of_le k₀.isLt hLM⟩, ?_, ?_⟩
                · simp [hs]
                · dsimp only [predP]
                  rw [dite_eq_left k₀.isLt, dite_eq_left hi1, DecisionTree.eval_map, hp]
                  simp
            · have hv_last : (⟨v.1.val, hi⟩ : Fin L) = lastL := Fin.ext (by dsimp [lastL]; omega)
              have hnot_ltL : ¬ (v.1.val + 1 < L) := hi1
              by_cases hiM : v.1.val + 1 < M
              · simp only [hiM, hi, hnot_ltL, ↓reduceDIte, hPs, hPp, hFs, hv_last]
                dsimp only [succP]
                rw [dite_eq_left hj, dite_eq_right hnot_ltL, DecisionTree.eval_map]
                have hnotL1 : ¬ (v.1.val + 1 < L) := hnot_ltL
                constructor
                · rintro ⟨k, hsk, _⟩
                  cases hs : (F.succ (lastL, ⟨v.2.val, hj⟩)).eval x with
                  | none => simp [hs] at hsk
                  | some _ => exact ⟨hj, by simp [hs]⟩
                · rintro ⟨_, hs⟩
                  refine ⟨v.2, by simp [hs], ?_⟩
                  dsimp only [predP]
                  rw [dite_eq_left hj, dite_eq_right hnotL1, DecisionTree.eval_map]
                  simp [hs]
              · simp only [hiM, hi, hnot_ltL, ↓reduceDIte, hPs, hFs, hv_last]
                dsimp only [succP]
                rw [dite_eq_left hj, dite_eq_right hnot_ltL, DecisionTree.eval_map]
                cases hs : (F.succ (lastL, ⟨v.2.val, hj⟩)).eval x <;> simp [hj, hs]
          · have hnot_ltL : ¬ (v.1.val + 1 < L) := by omega
            have hlast_nl : ¬ (lastL.val + 1 < L) := by dsimp [lastL]; omega
            by_cases hiM : v.1.val + 1 < M
            · simp only [hiM, hi, hlast_nl, ↓reduceDIte, hPs, hPp, hFs]
              dsimp only [succP]
              rw [dite_eq_left hj, dite_eq_right hnot_ltL, DecisionTree.eval_map]
              have hnotL1 : ¬ (v.1.val + 1 < L) := by omega
              constructor
              · rintro ⟨k, hsk, _⟩
                cases hs : (F.succ (lastL, ⟨v.2.val, hj⟩)).eval x with
                | none => simp [hs] at hsk
                | some _ => exact ⟨hj, by simp [hs]⟩
              · rintro ⟨_, hs⟩
                refine ⟨v.2, by simp [hs], ?_⟩
                dsimp only [predP]
                rw [dite_eq_left hj, dite_eq_right hnotL1, DecisionTree.eval_map]
                simp [hs]
            · simp only [hiM, hi, hlast_nl, ↓reduceDIte, hPs, hFs]
              dsimp only [succP]
              rw [dite_eq_left hj, dite_eq_right hnot_ltL, DecisionTree.eval_map]
              cases hs : (F.succ (lastL, ⟨v.2.val, hj⟩)).eval x <;> simp [hj, hs]
        · constructor
          · intro hact
            split_ifs at hact with hiM
            · rcases hact with ⟨k, hsk, _⟩
              rw [hPs] at hsk; dsimp only [succP] at hsk
              rw [dite_eq_right hj, DecisionTree.eval_leaf] at hsk; cases hsk
            · rw [hPs] at hact; dsimp only [succP] at hact
              rw [dite_eq_right hj, DecisionTree.eval_leaf] at hact; cases hact
          · rintro ⟨hj', _⟩; exact (hj hj').elim
      change soplRel y u at hu
      rcases hu with ⟨hu1, hu2, hna⟩ | ⟨hulast, hact⟩ | ⟨hna, hpos, a, hp, hs⟩
      · dsimp only [solP]
        rw [dite_eq_left (by omega : u.2.val < L), dite_eq_left (by omega : u.1.val < L)]
        refine hsolF (⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩)
          (Or.inl ⟨hu1, hu2, fun hact => hna ?_⟩)
        exact (hact_iff u).mpr ⟨by omega, by simp [show u.1.val < L by omega, hact]⟩
      · rcases (hact_iff u).mp hact with ⟨hj, hactF⟩
        dsimp only [solP]
        rw [dite_eq_left hj]
        by_cases hi : u.1.val < L
        · rw [dite_eq_left hi]
          rw [dite_eq_left hi] at hactF
          exact hsolF _ (Or.inr (Or.inl ⟨by dsimp; omega, hactF⟩))
        · rw [dite_eq_right hi]
          rw [dite_eq_right hi] at hactF
          exact hsolF _ (Or.inr (Or.inl ⟨by dsimp [lastL]; omega, hactF⟩))
      · rw [hPp] at hp; rw [hPs] at hs
        have hj : u.2.val < L := by
          by_contra hnot; dsimp only [predP] at hp
          rw [dite_eq_right hnot, DecisionTree.eval_leaf] at hp; cases hp
        by_cases hi : u.1.val < L
        · dsimp only [predP] at hp
          rw [dite_eq_left hj, dite_eq_left hi, DecisionTree.eval_map] at hp
          cases hp0 : (F.pred (⟨u.1.val, hi⟩, ⟨u.2.val, hj⟩)).eval x with
          | none => simp [hp0] at hp
          | some a₀ =>
            simp only [hp0, Option.map_some, Option.some.injEq] at hp
            subst hp
            have hprev_lt : (u.1.val - 1) + 1 < L := by omega
            dsimp only [succP] at hs
            rw [dite_eq_left a₀.isLt, dite_eq_left hprev_lt, DecisionTree.eval_map] at hs
            cases hs0 : (F.succ (⟨u.1.val - 1, by omega⟩, a₀)).eval x with
            | none => simp [hs0] at hs
            | some c₀ =>
              simp only [hs0, Option.map_some, Option.some.injEq] at hs
              have hc₀ : c₀ = ⟨u.2.val, hj⟩ := Fin.ext (by simpa using congrArg Fin.val hs)
              subst hc₀
              dsimp only [solP]
              rw [dite_eq_left hj, dite_eq_left hi]
              refine hsolF (⟨u.1.val, hi⟩, ⟨u.2.val, hj⟩) (Or.inr (Or.inr ⟨fun hact => hna ?_,
                hpos, a₀, by rw [hFp]; exact hp0, by rw [hFs]; exact hs0⟩))
              exact (hact_iff u).mpr ⟨hj, by simp [hi, hact]⟩
        · exfalso
          dsimp only [predP] at hp
          rw [dite_eq_left hj, dite_eq_right hi, DecisionTree.eval_map] at hp
          cases hsL : (F.succ (lastL, ⟨u.2.val, hj⟩)).eval x with
          | none => simp [hsL] at hp
          | some _ =>
            apply hna
            rw [hact_iff]
            refine ⟨hj, ?_⟩
            rw [dite_eq_right hi]
            simp only [gridActive_iff]
            have hnl : ¬ (lastL.val + 1 < L) := by dsimp [lastL]; omega
            simp [hnl, hFs, hsL]
  }, ?_, ?_, ?_⟩
  · intro u; dsimp only [succP]; split_ifs
    · rw [DecisionTree.depth_map]; exact hd.1 _
    · rw [DecisionTree.depth_map]; exact hd.1 _
    · simp [DecisionTree.depth_leaf]
  · intro u; dsimp only [predP]; split_ifs
    · rw [DecisionTree.depth_map]; exact hd.2.1 _
    · rw [DecisionTree.depth_map]; exact hd.1 _
    · simp [DecisionTree.depth_leaf]
  · intro u; dsimp only [solP]; split_ifs <;> exact hd.2.2 _

/-- Convert any depth-`d` `SoPL_M` pointer formulation of `R` into a depth-`d` decision-tree
formulation from `R` to `S(soplCNF M)`. -/
public theorem gridPtr_to_soplCNF_formulation {ι O : Type*} {R : TotalSearchProblem ι O}
    {M d : ℕ} [NeZero M] (F : GridPtrFormulation R M false) (hd : F.HasDepth d) :
    ∃ F' : Formulation R (searchProblemOfCNF (soplCNF M) (not_satisfiable_soplCNF M)),
      F'.HasDepth d := by
  classical
  let fDT : GridVar M → DecisionTree ι Bool
    | (false, u, t) => (F.succ u).map fun o => encodeOpt M (ptrBits M) o t
    | (true, u, t) => (F.pred u).map fun o => encodeOpt M (ptrBits M) o t
  let gDT (idx : Fin (soplCNF M).length) : DecisionTree ι O :=
    F.sol (Classical.choose (soplCNF_clause_sound_node M (List.get_mem (soplCNF M) idx)))
  refine ⟨⟨fDT, gDT, fun x idx hidx => ?_⟩, ?_, ?_⟩
  · set u₀ := Classical.choose (soplCNF_clause_sound_node M (List.get_mem (soplCNF M) idx))
    have hu₀ : soplRel (fun w => (fDT w).eval x) u₀ :=
      Classical.choose_spec (soplCNF_clause_sound_node M (List.get_mem (soplCNF M) idx)) _ hidx
    refine F.correct x u₀ ?_
    change soplRel _ u₀
    convert hu₀ using 1
    funext ⟨b, u, t⟩; cases b <;> simp [fDT, DecisionTree.eval_map]
  · rintro ⟨b, u, t⟩
    cases b <;> simp only [fDT, DecisionTree.depth_map]
    · exact hd.1 u
    · exact hd.2.1 u
  · intro idx; exact hd.2.2 _

/-! ## Bit-block reading helper and self-formulations for `sodCNF`, `solCNF`, `soplCNF` -/

private def readBitsDT {V : Type*} [DecidableEq V] {k : ℕ} (vars : Fin k → V) :
    DecisionTree V (Fin k → Bool) :=
  DecisionTree.queryAll (fun x t => x (vars t)) ((List.finRange k).map vars) (fun _ => false)

private theorem eval_readBitsDT {V : Type*} [DecidableEq V] {k : ℕ}
    (vars : Fin k → V) (x : V → Bool) :
    (readBitsDT vars).eval x = fun t => x (vars t) := by
  unfold readBitsDT
  rw [DecisionTree.eval_queryAll]
  funext t
  have hmem : vars t ∈ (List.finRange k).map vars :=
    List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
  simp [hmem]

private theorem depth_readBitsDT_le {V : Type*} [DecidableEq V] {k : ℕ} (vars : Fin k → V) :
    (readBitsDT vars).depth ≤ k := by
  unfold readBitsDT
  exact le_trans (DecisionTree.depth_queryAll_le _ _ _)
    (by simp only [List.length_map, List.length_finRange, le_refl])

private theorem eval_blockNeClause_false_of_decodeNat {V : Type*} {k : ℕ}
    (vars : Fin k → V) (x : V → Bool) :
    (blockNeClause vars (decodeNat fun t => x (vars t))).eval x = false := by
  rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, bitOfNat_decodeNat]

private theorem eval_append_false {V : Type*} {c₁ c₂ : Clause V} {x : V → Bool}
    (h1 : c₁.eval x = false) (h2 : c₂.eval x = false) :
    (c₁ ++ c₂).eval x = false := by
  rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
  rintro ⟨l, hl, hxl⟩
  rcases List.mem_append.mp hl with h | h
  · have := (Clause.eval_eq_true_iff x c₁).mpr ⟨l, h, hxl⟩
    rw [h1] at this; exact Bool.false_ne_true this
  · have := (Clause.eval_eq_true_iff x c₂).mpr ⟨l, h, hxl⟩
    rw [h2] at this; exact Bool.false_ne_true this

private theorem mem_sodNullVals_of_decodeOpt_none {n : ℕ} {b : Fin (ptrBits n) → Bool}
    (hnone : decodeOpt n b = none) : decodeNat b ∈ sodNullVals n := by
  have hlt : decodeNat b < 2 ^ ptrBits n := decodeNat_lt b
  simp only [decodeOpt_eq_dite] at hnone
  by_cases hc : 0 < decodeNat b ∧ decodeNat b ≤ n
  · rw [dite_eq_left hc] at hnone; cases hnone
  · simp only [sodNullVals_eq_cons]
    by_cases h0 : decodeNat b = 0
    · simp [h0]
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hlt,
        decide_eq_true (by omega)⟩)

private theorem mem_lineZeroVals_of_decodeFin_zero {n : ℕ} [NeZero n] {b : Fin (finBits n) → Bool}
    (h0 : (decodeFin n b).val = 0) : decodeNat b ∈ lineZeroVals n := by
  have hlt : decodeNat b < 2 ^ finBits n := decodeNat_lt b
  simp only [decodeFin_eq_dite] at h0
  split_ifs at h0 with hlt_n
  · have : decodeNat b = 0 := h0; simp [lineZeroVals_eq_cons, this]
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hlt,
      decide_eq_true (by omega)⟩)

private theorem mem_lineEqVals_of_decodeFin_eq {n : ℕ} [NeZero n] {b : Fin (finBits n) → Bool}
    {u : Fin n} (heq : decodeFin n b = u) : decodeNat b ∈ lineEqVals n u := by
  simp only [lineEqVals_eq_ite]
  by_cases hu0 : u.val = 0
  · rw [ite_eq_left hu0]
    exact mem_lineZeroVals_of_decodeFin_zero (by rw [heq, hu0])
  · rw [ite_eq_right hu0, List.mem_singleton]
    simp only [decodeFin_eq_dite] at heq
    split_ifs at heq with hlt_n
    · exact congrArg Fin.val heq
    · exfalso; exact hu0 (congrArg Fin.val heq).symm

private theorem mem_lineNeVals_of_decodeFin_ne {n : ℕ} [NeZero n] {b : Fin (finBits n) → Bool}
    {u : Fin n} (hne : decodeFin n b ≠ u) : decodeNat b ∈ lineNeVals n u := by
  have hlt : decodeNat b < 2 ^ finBits n := decodeNat_lt b
  simp only [lineNeVals_eq_filter]
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
  by_cases hu0 : u.val = 0
  · rw [ite_eq_left hu0, decide_eq_true_eq]
    simp only [decodeFin_eq_dite] at hne
    split_ifs at hne with hlt_n
    · refine ⟨?_, hlt_n⟩
      have : decodeNat b ≠ 0 := fun h => hne (Fin.ext (by dsimp; omega))
      omega
    · exact (hne (Fin.ext (by dsimp; omega))).elim
  · rw [ite_eq_right hu0, decide_eq_true_eq]
    intro heq
    apply hne
    simp only [decodeFin_eq_dite]; rw [heq, dite_eq_left u.isLt]

/-- Unsatisfiability of `sodCNF n`. -/
public theorem not_satisfiable_sodCNF (n : ℕ) [NeZero n] : ¬ (sodCNF n).Satisfiable := by
  rintro ⟨x, hx⟩
  rw [eval_sodCNF_eq_true_iff] at hx
  rcases exists_sodRel x with ⟨u, hu⟩
  exact hx u hu

/-- Unsatisfiability of `solCNF n`. -/
public theorem not_satisfiable_solCNF (n : ℕ) [NeZero n] : ¬ (solCNF n).Satisfiable := by
  rintro ⟨x, hx⟩
  rw [eval_solCNF_eq_true_iff] at hx
  rcases exists_solRel x with ⟨v, hv⟩
  exact hx v hv

/-- Self-pointer `SoD_n` formulation of `S(sodCNF n)` of depth `≤ 2 * ptrBits n`. -/
public theorem sodCNF_self_ptrFormulation (n : ℕ) [NeZero n] :
    ∃ F : SoDPtrFormulation (searchProblemOfCNF (sodCNF n) (not_satisfiable_sodCNF n)) n,
      F.HasDepth (2 * ptrBits n) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hφ_pos : 0 < (sodCNF n).length := by
    by_contra h0
    have hnil : sodCNF n = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact not_satisfiable_sodCNF n ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
  let defIdx : Fin (sodCNF n).length := ⟨0, hφ_pos⟩
  let idxOf (c : Clause (SoDVar n)) : Fin (sodCNF n).length :=
    if h : c ∈ sodCNF n then Classical.choose (List.mem_iff_get.mp h) else defIdx
  have hidxOf : ∀ {c : Clause (SoDVar n)} (h : c ∈ sodCNF n), (sodCNF n).get (idxOf c) = c := by
    intro c h; dsimp only [idxOf]; rw [dite_eq_left h]
    exact Classical.choose_spec (List.mem_iff_get.mp h)
  let succDT (u : Fin n × Fin n) : DecisionTree (SoDVar n) (Option (Fin n)) :=
    (readBitsDT (sodSuccVar u)).map (decodeOpt n)
  let solDT (u : Fin n × Fin n) : DecisionTree (SoDVar n) (Fin (sodCNF n).length) :=
    (readBitsDT (sodSuccVar u)).bind fun b1 =>
      if h0 : u.1.val = 0 ∧ u.2.val = 0 ∧ decodeOpt n b1 = none then
        DecisionTree.leaf (idxOf (blockNeClause (sodSuccVar (z, z)) (decodeNat b1)))
      else if hlast : u.1.val + 1 = n then
        match decodeOpt n b1 with
        | some k => DecisionTree.leaf (idxOf (blockNeClause (sodSuccVar (last, u.2)) (k.val + 1)))
        | none => DecisionTree.leaf defIdx
      else
        match decodeOpt n b1 with
        | none => DecisionTree.leaf defIdx
        | some k =>
          (readBitsDT (sodSuccVar (⟨u.1.val + 1, by omega⟩, k))).map fun b2 =>
            idxOf (blockNeClause (sodSuccVar u) (k.val + 1) ++
              blockNeClause (sodSuccVar (⟨u.1.val + 1, by omega⟩, k)) (decodeNat b2))
  refine ⟨⟨succDT, solDT, fun x u hu => ?_⟩, ?_, ?_⟩
  · have hsod : ∀ v, sodSucc (fun p => encodeOpt n (ptrBits n) ((succDT p.1).eval x) p.2) v =
        sodSucc x v := fun v => by
      simp only [sodSucc_eq_decodeOpt]
      rw [decodeOpt_encodeOpt (lt_two_pow_ptrBits n)]
      simp [succDT, DecisionTree.eval_map, eval_readBitsDT, sodSuccVar_apply]
    have hsol_x : sodRel x u := by
      simp only [sodRel_iff, sodActive_iff] at hu ⊢
      simpa only [hsod] using hu
    change ((sodCNF n).get ((solDT u).eval x)).eval x = false
    dsimp only [solDT]
    rw [DecisionTree.eval_bind, eval_readBitsDT]
    set b1 : Fin (ptrBits n) → Bool := fun t => x (sodSuccVar u t)
    have hdec1 : decodeOpt n b1 = sodSucc x u := rfl
    rcases hsol_x with ⟨hu1, hu2, hna⟩ | ⟨hulast, hact⟩ | ⟨hilt, k, hsk, hna⟩
    · have hnone : decodeOpt n b1 = none := by
        cases h : decodeOpt n b1 with
        | none => rfl
        | some k => exfalso; exact hna (by rw [sodActive_iff, ← hdec1, h]; rfl)
      have hc0 : u.1.val = 0 ∧ u.2.val = 0 ∧ decodeOpt n b1 = none := ⟨hu1, hu2, hnone⟩
      rw [dite_eq_left hc0, DecisionTree.eval_leaf]
      have hmem : blockNeClause (sodSuccVar (z, z)) (decodeNat b1) ∈ sodCNF n := by
        simp only [sodCNF_eq_append]; simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨decodeNat b1, mem_sodNullVals_of_decodeOpt_none hnone, rfl⟩)
      rw [hidxOf hmem]
      have huz : u = (z, z) := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
      rw [← huz]; exact eval_blockNeClause_false_of_decodeNat (sodSuccVar u) x
    · have hnot0 : ¬ (u.1.val = 0 ∧ u.2.val = 0 ∧ decodeOpt n b1 = none) := by
        rintro ⟨_, _, hn0⟩; rw [sodActive_iff, ← hdec1, hn0] at hact; simp at hact
      rw [dite_eq_right hnot0, dite_eq_left hulast]
      cases h : decodeOpt n b1 with
      | none => rw [sodActive_iff, ← hdec1, h] at hact; simp at hact
      | some k =>
        rw [DecisionTree.eval_leaf]
        have hmem : blockNeClause (sodSuccVar (last, u.2)) (k.val + 1) ∈ sodCNF n := by
          simp only [sodCNF_eq_append]; simp only [List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_finRange, true_and]
          exact Or.inl (Or.inr ⟨u.2, k, rfl⟩)
        rw [hidxOf hmem]
        have hul : (last, u.2) = u := Prod.ext (Fin.ext (by dsimp [last]; omega)) rfl
        rw [hul, ← (decodeOpt_eq_some_iff b1 k).mp h]
        exact eval_blockNeClause_false_of_decodeNat (sodSuccVar u) x
    · have hnot0 : ¬ (u.1.val = 0 ∧ u.2.val = 0 ∧ decodeOpt n b1 = none) := by
        rintro ⟨_, _, hn0⟩; rw [hdec1, hsk] at hn0; cases hn0
      have hnotlast : ¬ (u.1.val + 1 = n) := by omega
      rw [dite_eq_right hnot0, dite_eq_right hnotlast]
      have h1 : decodeOpt n b1 = some k := hsk
      rw [h1, DecisionTree.eval_map, eval_readBitsDT]
      set b2 : Fin (ptrBits n) → Bool := fun t => x (sodSuccVar (⟨u.1.val + 1, hilt⟩, k) t)
      have hnone2 : decodeOpt n b2 = none := by
        cases h : decodeOpt n b2 with
        | none => rfl
        | some k' =>
          exfalso
          exact hna (by
            rw [sodActive_iff,
              sodSucc_eq_decodeOpt]; change (decodeOpt n b2).isSome = true; rw [h]; rfl)
      have hmem : blockNeClause (sodSuccVar u) (k.val + 1) ++
          blockNeClause (sodSuccVar (⟨u.1.val + 1, hilt⟩, k)) (decodeNat b2) ∈ sodCNF n := by
        simp only [sodCNF_eq_append]; simp only [List.mem_append, List.mem_flatMap,
          List.mem_finRange, true_and]
        refine Or.inr ⟨u.1, ?_⟩
        rw [dite_eq_left hilt]
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨u.2, k, decodeNat b2, mem_sodNullVals_of_decodeOpt_none hnone2, rfl⟩
      rw [hidxOf hmem]
      exact eval_append_false
        (by
          rw [← (decodeOpt_eq_some_iff b1 k).mp h1]
          exact eval_blockNeClause_false_of_decodeNat _ x)
        (eval_blockNeClause_false_of_decodeNat _ x)
  · intro u
    dsimp only [succDT]; rw [DecisionTree.depth_map]
    exact le_trans (depth_readBitsDT_le _) (by omega)
  · intro u
    dsimp only [solDT]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits n) fun b1 => ?_)
      (by have := depth_readBitsDT_le (sodSuccVar u); omega)
    split_ifs
    · simp [DecisionTree.depth_leaf]
    · cases decodeOpt n b1 <;> simp [DecisionTree.depth_leaf]
    · cases decodeOpt n b1 with
      | none => simp [DecisionTree.depth_leaf]
      | some k => rw [DecisionTree.depth_map]; exact depth_readBitsDT_le _

/-- Self-pointer `SoL_n` formulation of `S(solCNF n)` of depth `≤ 4 * finBits n`. -/
public theorem solCNF_self_ptrFormulation (n : ℕ) [NeZero n] :
    ∃ F : LinePtrFormulation (searchProblemOfCNF (solCNF n) (not_satisfiable_solCNF n)) n false,
      F.HasDepth (4 * finBits n) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  have hφ_pos : 0 < (solCNF n).length := by
    by_contra h0
    have hnil : solCNF n = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact not_satisfiable_solCNF n ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
  let defIdx : Fin (solCNF n).length := ⟨0, hφ_pos⟩
  let idxOf (c : Clause (LineVar n)) : Fin (solCNF n).length :=
    if h : c ∈ solCNF n then Classical.choose (List.mem_iff_get.mp h) else defIdx
  have hidxOf : ∀ {c : Clause (LineVar n)} (h : c ∈ solCNF n), (solCNF n).get (idxOf c) = c := by
    intro c h; dsimp only [idxOf]; rw [dite_eq_left h]
    exact Classical.choose_spec (List.mem_iff_get.mp h)
  let succDT (v : Fin n) : DecisionTree (LineVar n) (Fin n) :=
    (readBitsDT (lineSuccVar v)).map (decodeFin n)
  let predDT (v : Fin n) : DecisionTree (LineVar n) (Fin n) :=
    (readBitsDT (linePredVar v)).map (decodeFin n)
  let solDT (v : Fin n) : DecisionTree (LineVar n) (Fin (solCNF n).length) :=
    (readBitsDT (lineSuccVar v)).bind fun bsv =>
      let v' := decodeFin n bsv
      (readBitsDT (linePredVar v')).bind fun bpv' =>
        if v.val = 0 then
          if v'.val = 0 then
            DecisionTree.leaf (idxOf (blockNeClause (lineSuccVar z) (decodeNat bsv)))
          else
            DecisionTree.leaf (idxOf
              (blockNeClause (lineSuccVar z) v'.val ++
                blockNeClause (linePredVar v') (decodeNat bpv')))
        else
          (readBitsDT (linePredVar v)).bind fun bpv =>
            let u := decodeFin n bpv
            (readBitsDT (lineSuccVar u)).map fun bsu =>
              if v'.val = 0 then
                idxOf (blockNeClause (lineSuccVar u) v.val ++
                  blockNeClause (linePredVar v) (decodeNat bpv) ++
                  blockNeClause (lineSuccVar v) (decodeNat bsv))
              else
                idxOf (blockNeClause (lineSuccVar u) v.val ++
                  blockNeClause (linePredVar v) (decodeNat bpv) ++
                  blockNeClause (lineSuccVar v) v'.val ++
                  blockNeClause (linePredVar v') (decodeNat bpv'))
  refine ⟨⟨succDT, predDT, solDT, ?_⟩, ?_, ?_, ?_⟩
  · intro x v y hv
    have hs : ∀ u, lineSucc y u = lineSucc x u := fun u => by
      have hev : (succDT u).eval x = lineSucc x u := by
        simp [succDT, DecisionTree.eval_map, eval_readBitsDT, lineSucc_eq_decodeFin,
          lineSuccVar_apply]
      rw [lineSucc_eq_decodeFin]
      exact (decodeFin_encodeFin (le_two_pow_finBits n) ((succDT u).eval x)).trans hev
    have hp : ∀ u, linePred y u = linePred x u := fun u => by
      have hev : (predDT u).eval x = linePred x u := by
        simp [predDT, DecisionTree.eval_map, eval_readBitsDT, linePred_eq_decodeFin,
          linePredVar_apply]
      rw [linePred_eq_decodeFin]
      exact (decodeFin_encodeFin (le_two_pow_finBits n) ((predDT u).eval x)).trans hev
    have hsol_x : solRel x v := by
      change solRel y v at hv
      simp only [solRel_iff, lineProperSink_iff, lineHasIn_iff, lineHasOut_iff] at hv ⊢
      simpa only [hs, hp] using hv
    change ((solCNF n).get ((solDT v).eval x)).eval x = false
    dsimp only [solDT]
    rw [DecisionTree.eval_bind, eval_readBitsDT]
    set bsv : Fin (finBits n) → Bool := fun t => x (lineSuccVar v t)
    set v' : Fin n := decodeFin n bsv
    have hv'_eq : v' = lineSucc x v := rfl
    rw [DecisionTree.eval_bind, eval_readBitsDT]
    set bpv' : Fin (finBits n) → Bool := fun t => x (linePredVar v' t)
    rcases hsol_x with ⟨hv0, hnout⟩ | ⟨hvne, ⟨_, hsu⟩, hnout⟩
    · have hvz : v = z := Fin.ext hv0
      rw [ite_eq_left hv0]
      by_cases hv'0 : v'.val = 0
      · rw [ite_eq_left hv'0, DecisionTree.eval_leaf]
        have hmem : blockNeClause (lineSuccVar z) (decodeNat bsv) ∈ solCNF n :=
          mem_solCNF_srcNonZero n (mem_lineZeroVals_of_decodeFin_zero hv'0)
        rw [hidxOf hmem, ← hvz]
        exact eval_blockNeClause_false_of_decodeNat (lineSuccVar v) x
      · rw [ite_eq_right hv'0, DecisionTree.eval_leaf]
        have hv'pos : 0 < v'.val := Nat.pos_of_ne_zero hv'0
        have hpv'_ne : decodeFin n bpv' ≠ z := by
          intro heq; apply hnout
          exact ⟨hv'0, by change decodeFin n bpv' = v; rw [heq, hvz]⟩
        have hmem : blockNeClause (lineSuccVar z) v'.val ++
            blockNeClause (linePredVar v') (decodeNat bpv') ∈ solCNF n :=
          mem_solCNF_srcMatch n hv'pos (mem_lineNeVals_of_decodeFin_ne hpv'_ne)
        rw [hidxOf hmem, ← hvz]
        have hdec_sv : decodeNat bsv = v'.val := by
          have h := mem_lineEqVals_of_decodeFin_eq (u := v') (b := bsv) rfl
          rw [lineEqVals_eq_ite, ite_eq_right hv'0, List.mem_singleton] at h; exact h
        exact eval_append_false
          (by rw [← hdec_sv]; exact eval_blockNeClause_false_of_decodeNat (lineSuccVar v) x)
          (eval_blockNeClause_false_of_decodeNat (linePredVar v') x)
    · rw [ite_eq_right hvne, DecisionTree.eval_bind, eval_readBitsDT]
      set bpv : Fin (finBits n) → Bool := fun t => x (linePredVar v t)
      set u : Fin n := decodeFin n bpv
      rw [DecisionTree.eval_map]
      have hvpos : 0 < v.val := Nat.pos_of_ne_zero hvne
      have hdec_su : decodeNat (fun t => x (lineSuccVar u t)) = v.val := by
        have h := mem_lineEqVals_of_decodeFin_eq (u := v) (b := fun t => x (lineSuccVar u t)) hsu
        rw [lineEqVals_eq_ite, ite_eq_right hvne, List.mem_singleton] at h; exact h
      have hu_raw : decodeNat bpv ∈ lineEqVals n u := mem_lineEqVals_of_decodeFin_eq rfl
      by_cases hv'0 : v'.val = 0
      · rw [ite_eq_left hv'0]
        have hmem : blockNeClause (lineSuccVar u) v.val ++
            blockNeClause (linePredVar v) (decodeNat bpv) ++
            blockNeClause (lineSuccVar v) (decodeNat bsv) ∈ solCNF n :=
          mem_solCNF_sinkNonZero n hvpos hu_raw (mem_lineZeroVals_of_decodeFin_zero hv'0)
        rw [hidxOf hmem]
        exact eval_append_false
          (eval_append_false
            (by rw [← hdec_su]; exact eval_blockNeClause_false_of_decodeNat (lineSuccVar u) x)
            (eval_blockNeClause_false_of_decodeNat (linePredVar v) x))
          (eval_blockNeClause_false_of_decodeNat (lineSuccVar v) x)
      · rw [ite_eq_right hv'0]
        have hv'pos : 0 < v'.val := Nat.pos_of_ne_zero hv'0
        have hpv'_ne : decodeFin n bpv' ≠ v := fun heq => hnout ⟨hv'0, heq⟩
        have hmem : blockNeClause (lineSuccVar u) v.val ++
            blockNeClause (linePredVar v) (decodeNat bpv) ++
            blockNeClause (lineSuccVar v) v'.val ++
            blockNeClause (linePredVar v') (decodeNat bpv') ∈ solCNF n :=
          mem_solCNF_sinkMatch n hvpos hv'pos hu_raw (mem_lineNeVals_of_decodeFin_ne hpv'_ne)
        rw [hidxOf hmem]
        have hdec_sv : decodeNat bsv = v'.val := by
          have h := mem_lineEqVals_of_decodeFin_eq (u := v') (b := bsv) rfl
          rw [lineEqVals_eq_ite, ite_eq_right hv'0, List.mem_singleton] at h; exact h
        exact eval_append_false
          (eval_append_false
            (eval_append_false
              (by rw [← hdec_su]; exact eval_blockNeClause_false_of_decodeNat (lineSuccVar u) x)
              (eval_blockNeClause_false_of_decodeNat (linePredVar v) x))
            (by rw [← hdec_sv]; exact eval_blockNeClause_false_of_decodeNat (lineSuccVar v) x))
          (eval_blockNeClause_false_of_decodeNat (linePredVar v') x)
  · intro v; dsimp only [succDT]; rw [DecisionTree.depth_map]
    exact le_trans (depth_readBitsDT_le _) (by omega)
  · intro v; dsimp only [predDT]; rw [DecisionTree.depth_map]
    exact le_trans (depth_readBitsDT_le _) (by omega)
  · intro v
    dsimp only [solDT]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := 3 * finBits n) fun bsv => ?_)
      (by have := depth_readBitsDT_le (lineSuccVar v); omega)
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * finBits n) fun bpv' => ?_)
      (by have := depth_readBitsDT_le (linePredVar (decodeFin n bsv)); omega)
    by_cases hv0 : v.val = 0
    · rw [ite_eq_left hv0]
      by_cases hv'0 : (decodeFin n bsv).val = 0
      · rw [ite_eq_left hv'0]; simp [DecisionTree.depth_leaf]
      · rw [ite_eq_right hv'0]; simp [DecisionTree.depth_leaf]
    · rw [ite_eq_right hv0]
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := finBits n) fun bpv => ?_)
        (by have := depth_readBitsDT_le (linePredVar v); omega)
      rw [DecisionTree.depth_map]
      exact depth_readBitsDT_le _

/-- Self-formulation from `S(sodCNF n)` to `sodProblem n` of depth `≤ 2 * ptrBits n`. -/
public theorem sodCNF_self_formulation (n : ℕ) [NeZero n] :
    ∃ F : Formulation (searchProblemOfCNF (sodCNF n) (not_satisfiable_sodCNF n)) (sodProblem n),
      F.HasDepth (2 * ptrBits n) := by
  obtain ⟨Fp, hFp⟩ := sodCNF_self_ptrFormulation n
  exact ⟨Fp.toSoDFormulation, Fp.toSoDFormulation_hasDepth hFp⟩

/-- Self-formulation from `S(soplCNF n)` to `soplProblem n` of depth `≤ 4 * ptrBits n`. -/
public theorem soplCNF_self_formulation (n : ℕ) [NeZero n] :
    ∃ F : Formulation (searchProblemOfCNF (soplCNF n) (not_satisfiable_soplCNF n)) (soplProblem n),
      F.HasDepth (4 * ptrBits n) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hφ_pos : 0 < (soplCNF n).length := by
    by_contra h0
    have hnil : soplCNF n = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact not_satisfiable_soplCNF n ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
  let defIdx : Fin (soplCNF n).length := ⟨0, hφ_pos⟩
  let idxOf (c : Clause (GridVar n)) : Fin (soplCNF n).length :=
    if h : c ∈ soplCNF n then Classical.choose (List.mem_iff_get.mp h) else defIdx
  have hidxOf : ∀ {c : Clause (GridVar n)} (h : c ∈ soplCNF n), (soplCNF n).get (idxOf c) = c := by
    intro c h; dsimp only [idxOf]; rw [dite_eq_left h]
    exact Classical.choose_spec (List.mem_iff_get.mp h)
  let gDT (u : Fin n × Fin n) : DecisionTree (GridVar n) (Fin (soplCNF n).length) :=
    (readBitsDT (gridSuccVar u)).bind fun bsu =>
      if h00 : u.1.val = 0 ∧ u.2.val = 0 then
        match decodeOpt n bsu with
        | none => DecisionTree.leaf (idxOf (blockNeClause (gridSuccVar (z, z)) (decodeNat bsu)))
        | some k =>
          if h1 : 1 < n then
            (readBitsDT (gridPredVar (⟨1, h1⟩, k))).map fun bpk =>
              idxOf (blockNeClause (gridSuccVar (z, z)) (k.val + 1) ++
                blockNeClause (gridPredVar (⟨1, h1⟩, k)) (decodeNat bpk))
          else DecisionTree.leaf (idxOf (soplActiveSinkClause n u.2 k))
      else if hlast : u.1.val + 1 = n then
        match decodeOpt n bsu with
        | some k => DecisionTree.leaf (idxOf (soplActiveSinkClause n u.2 k))
        | none =>
          if hpos : 0 < u.1.val then
            (readBitsDT (gridPredVar u)).bind fun bpu =>
              match decodeOpt n bpu with
              | none => DecisionTree.leaf defIdx
              | some a =>
                (readBitsDT (gridSuccVar (⟨u.1.val - 1, by omega⟩, a))).map fun _ =>
                  idxOf (blockNeClause (gridSuccVar (⟨n - 2, by omega⟩, a)) (u.2.val + 1) ++
                    blockNeClause (gridPredVar (last, u.2)) (a.val + 1) ++
                    blockNeClause (gridSuccVar (last, u.2)) (decodeNat bsu))
          else DecisionTree.leaf defIdx
      else if hpos : 0 < u.1.val then
        (readBitsDT (gridPredVar u)).bind fun bpu =>
          match decodeOpt n bpu with
          | none => DecisionTree.leaf defIdx
          | some a =>
            (readBitsDT (gridSuccVar (⟨u.1.val - 1, by omega⟩, a))).bind fun _ =>
              match decodeOpt n bsu with
              | none =>
                DecisionTree.leaf (idxOf
                  (blockNeClause (gridSuccVar (⟨u.1.val - 1, by omega⟩, a)) (u.2.val + 1) ++
                    blockNeClause (gridPredVar u) (a.val + 1) ++
                    blockNeClause (gridSuccVar u) (decodeNat bsu)))
              | some b =>
                (readBitsDT (gridPredVar (⟨u.1.val + 1, by omega⟩, b))).map fun bpb =>
                  idxOf (blockNeClause (gridSuccVar (⟨u.1.val - 1, by omega⟩, a)) (u.2.val + 1) ++
                    blockNeClause (gridPredVar u) (a.val + 1) ++
                    blockNeClause (gridSuccVar u) (b.val + 1) ++
                    blockNeClause (gridPredVar (⟨u.1.val + 1, by omega⟩, b)) (decodeNat bpb))
      else DecisionTree.leaf defIdx
  refine ⟨⟨fun v => DecisionTree.node v (DecisionTree.leaf false) (DecisionTree.leaf true),
      gDT, fun x u hu => ?_⟩, ?_, ?_⟩
  · have hfx : (fun v => (DecisionTree.node v (DecisionTree.leaf false)
        (DecisionTree.leaf true)).eval x) = x := by
      funext v; cases hx : x v <;> simp [DecisionTree.eval_node, DecisionTree.eval_leaf, hx]
    rw [hfx] at hu
    change ((soplCNF n).get ((gDT u).eval x)).eval x = false
    dsimp only [gDT]
    rw [DecisionTree.eval_bind, eval_readBitsDT]
    set bsu : Fin (ptrBits n) → Bool := fun t => x (gridSuccVar u t)
    rcases hu with ⟨hu1, hu2, hna⟩ | ⟨hulast, hact⟩ | ⟨hna, hpos, a, hpu, hsu⟩
    · have h00 : u.1.val = 0 ∧ u.2.val = 0 := ⟨hu1, hu2⟩
      have huz : u = (z, z) := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
      rw [dite_eq_left h00]
      cases hs : decodeOpt n bsu with
      | none =>
        rw [DecisionTree.eval_leaf]
        have hmem : blockNeClause (gridSuccVar (z, z)) (decodeNat bsu) ∈ soplCNF n := by
          simp only [soplCNF_eq_append]; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨decodeNat bsu,
            mem_sodNullVals_of_decodeOpt_none hs, rfl⟩)))
        rw [hidxOf hmem, ← huz]; exact eval_blockNeClause_false_of_decodeNat _ x
      | some k =>
        dsimp only
        by_cases h1 : 1 < n
        · rw [dite_eq_left h1, DecisionTree.eval_map, eval_readBitsDT]
          set bpk : Fin (ptrBits n) → Bool := fun t => x (gridPredVar (⟨1, h1⟩, k) t)
          have hne1 : decodeNat bpk ≠ 1 := by
            intro hdec1; apply hna
            simp only [gridActive_iff]
            rw [dite_eq_left (by omega : u.1.val + 1 < n)]
            refine ⟨k, hs, ?_⟩
            have hrow1 : (⟨u.1.val + 1, by omega⟩ : Fin n) = ⟨1, h1⟩ := Fin.ext (by dsimp; omega)
            rw [hrow1, gridPred_eq_decodeOpt, decodeOpt_eq_some_iff]; simpa [hu2, bpk,
              gridPredVar_apply] using hdec1
          have hmem : blockNeClause (gridSuccVar (z, z)) (k.val + 1) ++
              blockNeClause (gridPredVar (⟨1, h1⟩, k)) (decodeNat bpk) ∈ soplCNF n := by
            simp only [soplCNF_eq_append]; simp only [List.mem_append]
            refine Or.inl (Or.inl (Or.inr ?_))
            rw [dite_eq_left h1]
            simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter,
              List.mem_range, decide_eq_true_eq, true_and]
            exact ⟨k, decodeNat bpk, ⟨decodeNat_lt bpk, hne1⟩, rfl⟩
          rw [hidxOf hmem, ← huz]
          exact eval_append_false
            (by
            rw [← (decodeOpt_eq_some_iff bsu k).mp hs]
            exact eval_blockNeClause_false_of_decodeNat _ x)
            (eval_blockNeClause_false_of_decodeNat _ x)
        · exfalso; apply hna; simp only [gridActive_iff]
          rw [dite_eq_right (by omega : ¬ (u.1.val + 1 < n))]
          change (decodeOpt n bsu).isSome = true; rw [hs]; rfl
    · have hnotlt : ¬ (u.1.val + 1 < n) := by omega
      simp only [gridActive_iff] at hact; rw [dite_eq_right hnotlt] at hact
      cases hs : decodeOpt n bsu with
      | none => change (decodeOpt n bsu).isSome = true at hact; rw [hs] at hact; simp at hact
      | some k =>
        have hsink : ((soplCNF n).get (idxOf (soplActiveSinkClause n u.2 k))).eval x = false := by
          have hmem : soplActiveSinkClause n u.2 k ∈ soplCNF n := by
            simp only [soplCNF_eq_append]; simp only [List.mem_append, List.mem_flatMap,
              List.mem_map,
              List.mem_finRange, true_and]
            exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u.2, k, rfl⟩)))
          rw [hidxOf hmem]
          simp only [soplActiveSinkClause_eq_blockNeClause]
          have hu_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, u.2) = u :=
            Prod.ext (Fin.ext (by dsimp; omega)) rfl
          rw [hu_eq, ← (decodeOpt_eq_some_iff bsu k).mp hs]
          exact eval_blockNeClause_false_of_decodeNat _ x
        by_cases h00 : u.1.val = 0 ∧ u.2.val = 0
        · rw [dite_eq_left h00]; dsimp only
          rw [dite_eq_right (by omega : ¬ (1 < n)), DecisionTree.eval_leaf]
          exact hsink
        · rw [dite_eq_right h00, dite_eq_left hulast]; dsimp only
          rw [DecisionTree.eval_leaf]
          exact hsink
    · have hnot00 : ¬ (u.1.val = 0 ∧ u.2.val = 0) := fun h => by omega
      rw [dite_eq_right hnot00]
      by_cases hlast : u.1.val + 1 = n
      · rw [dite_eq_left hlast]
        have hs_none : decodeOpt n bsu = none := by
          cases h : decodeOpt n bsu with
          | none => rfl
          | some k =>
            exfalso; apply hna; simp only [gridActive_iff]
            rw [dite_eq_right (by omega : ¬ (u.1.val + 1 < n))]
            change (decodeOpt n bsu).isSome = true; rw [h]; rfl
        rw [hs_none]; dsimp only
        rw [dite_eq_left hpos, DecisionTree.eval_bind, eval_readBitsDT]
        have hpu' : decodeOpt n (fun t => x (gridPredVar u t)) = some a := hpu
        rw [hpu']; dsimp only
        rw [DecisionTree.eval_map]
        have hn2 : 1 < n := by omega
        have hmem : blockNeClause (gridSuccVar (⟨n - 2, by omega⟩, a)) (u.2.val + 1) ++
            blockNeClause (gridPredVar (last, u.2)) (a.val + 1) ++
            blockNeClause (gridSuccVar (last, u.2)) (decodeNat bsu) ∈ soplCNF n := by
          simp only [soplCNF_eq_append]; simp only [List.mem_append]
          refine Or.inr ?_
          rw [dite_eq_left hn2]
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨a, u.2, decodeNat bsu, mem_sodNullVals_of_decodeOpt_none hs_none, rfl⟩
        rw [hidxOf hmem]
        have hprev_eq : (⟨n - 2, by omega⟩ : Fin n) = ⟨u.1.val - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hlast_eq : (last, u.2) = u := Prod.ext (Fin.ext (by dsimp [last]; omega)) rfl
        rw [hprev_eq, hlast_eq]
        exact eval_append_false
          (eval_append_false
            (by
              rw [← (decodeOpt_eq_some_iff _ u.2).mp hsu]
              exact eval_blockNeClause_false_of_decodeNat _ x)
            (by
              rw [← (decodeOpt_eq_some_iff _ a).mp hpu]
              exact eval_blockNeClause_false_of_decodeNat _ x))
          (eval_blockNeClause_false_of_decodeNat _ x)
      · rw [dite_eq_right hlast, dite_eq_left hpos, DecisionTree.eval_bind, eval_readBitsDT]
        have hpu' : decodeOpt n (fun t => x (gridPredVar u t)) = some a := hpu
        rw [hpu']; dsimp only
        rw [DecisionTree.eval_bind]
        let i : Fin n := ⟨u.1.val - 1, by omega⟩
        have hi2 : i.val + 2 < n := by dsimp [i]; omega
        have hu1_eq : (⟨i.val + 1, by dsimp [i]; omega⟩ : Fin n) = u.1 :=
          Fin.ext (by dsimp [i]; omega)
        have hu_eq : (⟨i.val + 1, by dsimp [i]; omega⟩, u.2) = u := Prod.ext hu1_eq rfl
        cases hs : decodeOpt n bsu with
        | none =>
          rw [DecisionTree.eval_leaf]
          have hmem : blockNeClause (gridSuccVar (i, a)) (u.2.val + 1) ++
              blockNeClause (gridPredVar u) (a.val + 1) ++
              blockNeClause (gridSuccVar u) (decodeNat bsu) ∈ soplCNF n := by
            simp only [soplCNF_eq_append]; simp only [List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨i, ?_⟩
            rw [dite_eq_left hi2]
            simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange, true_and]
            refine ⟨a, u.2, Or.inl ⟨decodeNat bsu, mem_sodNullVals_of_decodeOpt_none hs, ?_⟩⟩
            rw [hu_eq]
          rw [hidxOf hmem]
          exact eval_append_false
            (eval_append_false
              (by
                rw [← (decodeOpt_eq_some_iff _ u.2).mp hsu]
                exact eval_blockNeClause_false_of_decodeNat _ x)
              (by
                rw [← (decodeOpt_eq_some_iff _ a).mp hpu]
                exact eval_blockNeClause_false_of_decodeNat _ x))
            (eval_blockNeClause_false_of_decodeNat _ x)
        | some b =>
          rw [DecisionTree.eval_map, eval_readBitsDT]
          set bpb : Fin (ptrBits n) → Bool :=
            fun t => x (gridPredVar (⟨u.1.val + 1, by omega⟩, b) t)
          have hneb : decodeNat bpb ≠ u.2.val + 1 := by
            intro hdec; apply hna; simp only [gridActive_iff]
            rw [dite_eq_left (by omega : u.1.val + 1 < n)]
            refine ⟨b, hs, ?_⟩
            rw [gridPred_eq_decodeOpt, decodeOpt_eq_some_iff]; exact hdec
          have hi2_eq : (⟨i.val + 2, hi2⟩ : Fin n) = ⟨u.1.val + 1, by omega⟩ :=
            Fin.ext (by dsimp [i]; omega)
          have hmem : blockNeClause (gridSuccVar (i, a)) (u.2.val + 1) ++
              blockNeClause (gridPredVar u) (a.val + 1) ++
              blockNeClause (gridSuccVar u) (b.val + 1) ++
              blockNeClause (gridPredVar (⟨u.1.val + 1, by omega⟩, b)) (decodeNat bpb) ∈
              soplCNF n := by
            simp only [soplCNF_eq_append]; simp only [List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨i, ?_⟩
            rw [dite_eq_left hi2]
            simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
              List.mem_filter, List.mem_range, decide_eq_true_eq, true_and]
            refine ⟨a, u.2, Or.inr ⟨b, decodeNat bpb, ⟨decodeNat_lt bpb, hneb⟩, ?_⟩⟩
            rw [hu_eq, hi2_eq]
          rw [hidxOf hmem]
          exact eval_append_false
            (eval_append_false
              (eval_append_false
                (by
                  rw [← (decodeOpt_eq_some_iff _ u.2).mp hsu]
                  exact eval_blockNeClause_false_of_decodeNat _ x)
                (by
                  rw [← (decodeOpt_eq_some_iff _ a).mp hpu]
                  exact eval_blockNeClause_false_of_decodeNat _ x))
              (by
                rw [← (decodeOpt_eq_some_iff bsu b).mp hs]
                exact eval_blockNeClause_false_of_decodeNat _ x))
            (eval_blockNeClause_false_of_decodeNat _ x)
  · intro v
    simp only [DecisionTree.depth_node, DecisionTree.depth_leaf, max_self]
    have hpb : 1 ≤ ptrBits n := Nat.clog_pos (by decide) (by omega)
    omega
  · intro u
    dsimp only [gDT]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := 3 * ptrBits n) fun bsu => ?_)
      (by have := depth_readBitsDT_le (gridSuccVar u); omega)
    by_cases h00 : u.1.val = 0 ∧ u.2.val = 0
    · rw [dite_eq_left h00]
      cases decodeOpt n bsu with
      | none => simp [DecisionTree.depth_leaf]
      | some k =>
        dsimp only
        by_cases h1 : 1 < n
        · rw [dite_eq_left h1, DecisionTree.depth_map]
          exact le_trans (depth_readBitsDT_le _) (by omega)
        · rw [dite_eq_right h1]; simp [DecisionTree.depth_leaf]
    · rw [dite_eq_right h00]
      by_cases hlast : u.1.val + 1 = n
      · rw [dite_eq_left hlast]
        cases decodeOpt n bsu with
        | some k => simp [DecisionTree.depth_leaf]
        | none =>
          dsimp only
          by_cases hpos : 0 < u.1.val
          · rw [dite_eq_left hpos]
            refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * ptrBits n) fun bpu => ?_)
              (by have := depth_readBitsDT_le (gridPredVar u); omega)
            cases decodeOpt n bpu with
            | none => simp [DecisionTree.depth_leaf]
            | some a =>
              rw [DecisionTree.depth_map]; exact le_trans (depth_readBitsDT_le _) (by omega)
          · rw [dite_eq_right hpos]; simp [DecisionTree.depth_leaf]
      · rw [dite_eq_right hlast]
        by_cases hpos : 0 < u.1.val
        · rw [dite_eq_left hpos]
          refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * ptrBits n) fun bpu => ?_)
            (by have := depth_readBitsDT_le (gridPredVar u); omega)
          cases decodeOpt n bpu with
          | none => simp [DecisionTree.depth_leaf]
          | some a =>
            refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits n) fun _ => ?_)
              (by have := depth_readBitsDT_le (gridSuccVar (⟨u.1.val - 1, by omega⟩, a)); omega)
            cases decodeOpt n bsu with
            | none => simp [DecisionTree.depth_leaf]
            | some b => rw [DecisionTree.depth_map]; exact depth_readBitsDT_le _
        · rw [dite_eq_right hpos]; simp [DecisionTree.depth_leaf]

/-! ## `Nodup` properties of `sodCNF` and `soplCNF` -/

private theorem blockNeClause_nodup {V : Type*} {k : ℕ} {vars : Fin k → V}
    (hinj : Function.Injective vars) (v : ℕ) : (blockNeClause vars v).Nodup := by
  simp only [blockNeClause_eq_map]
  refine List.Nodup.map (fun t₁ t₂ h => hinj (congrArg Prod.fst h)) (List.nodup_finRange k)

private theorem blockNeClause_disjoint {V : Type*} {k : ℕ} {v₁ v₂ : Fin k → V}
    (hdisj : ∀ t₁ t₂, v₁ t₁ ≠ v₂ t₂) (w₁ w₂ : ℕ) :
    ∀ a ∈ blockNeClause v₁ w₁, ∀ b ∈ blockNeClause v₂ w₂, a ≠ b := by
  intro a ha b hb hEq
  subst hEq
  simp only [blockNeClause_eq_map, List.mem_map, List.mem_finRange, true_and] at ha hb
  rcases ha with ⟨t₁, rfl⟩
  rcases hb with ⟨t₂, hEq'⟩
  exact hdisj t₁ t₂ (congrArg Prod.fst hEq').symm

/-- Every clause of `sodCNF n` is duplicate-free. -/
public theorem sodCNF_nodup (n : ℕ) [NeZero n] : ∀ c ∈ sodCNF n, c.Nodup := by
  intro c hc
  have hinj : ∀ u : Fin n × Fin n, Function.Injective (sodSuccVar u) :=
    fun _ _ _ h => (Prod.mk.inj h).2
  simp only [sodCNF_eq_append] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
  rcases hc with (⟨w, _, rfl⟩ | ⟨j, k, rfl⟩) | ⟨i, hi⟩
  · exact blockNeClause_nodup (hinj _) w
  · exact blockNeClause_nodup (hinj _) _
  · split_ifs at hi with hilt
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, k, w, _, rfl⟩
      refine List.nodup_append.mpr ⟨blockNeClause_nodup (hinj _) _, blockNeClause_nodup (hinj _) _,
        blockNeClause_disjoint (fun _ _ h => ?_) _ _⟩
      have h1 := congrArg (fun p : SoDVar n => p.1.1.val) h
      simp only [sodSuccVar_apply] at h1; omega
    · simp at hi

/-- Every clause of `soplCNF n` is duplicate-free. -/
public theorem soplCNF_nodup (n : ℕ) [NeZero n] : ∀ c ∈ soplCNF n, c.Nodup := by
  intro c hc
  have hinjS : ∀ u : Fin n × Fin n, Function.Injective (gridSuccVar u) :=
    fun _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2
  have hinjP : ∀ u : Fin n × Fin n, Function.Injective (gridPredVar u) :=
    fun _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2
  have hSP : ∀ (u v : Fin n × Fin n) (t₁ t₂ : Fin (ptrBits n)),
      gridSuccVar u t₁ ≠ gridPredVar v t₂ := fun _ _ _ _ h => by
    cases (Prod.mk.inj h).1
  have hSS : ∀ {u v : Fin n × Fin n}, u.1.val ≠ v.1.val →
      ∀ t₁ t₂, gridSuccVar u t₁ ≠ gridSuccVar v t₂ := fun hne _ _ h =>
    hne (congrArg (fun p : GridVar n => p.2.1.1.val) h)
  have hPP : ∀ {u v : Fin n × Fin n}, u.1.val ≠ v.1.val →
      ∀ t₁ t₂, gridPredVar u t₁ ≠ gridPredVar v t₂ := fun hne _ _ h =>
    hne (congrArg (fun p : GridVar n => p.2.1.1.val) h)
  simp only [soplCNF_eq_append] at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨j, k, rfl⟩
    exact blockNeClause_nodup (hinjS _) _
  · simp only [List.mem_map] at h2
    rcases h2 with ⟨v, _, rfl⟩
    exact blockNeClause_nodup (hinjS _) _
  · split_ifs at h3 with h1
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter,
        List.mem_range, true_and] at h3
      rcases h3 with ⟨k, v, _, rfl⟩
      exact List.nodup_append.mpr ⟨blockNeClause_nodup (hinjS _) _,
        blockNeClause_nodup (hinjP _) _, blockNeClause_disjoint (hSP _ _) _ _⟩
    · simp at h3
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
    rcases h4 with ⟨i, hi⟩
    split_ifs at hi with hi2
    · simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
        List.mem_filter, List.mem_range, true_and] at hi
      rcases hi with ⟨j, a, ⟨v, _, rfl⟩ | ⟨b, w, _, rfl⟩⟩
      · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨blockNeClause_nodup (hinjS _) _,
            blockNeClause_nodup (hinjP _) _, blockNeClause_disjoint (hSP _ _) _ _⟩,
          blockNeClause_nodup (hinjS _) _, fun l₁ hl1 l₂ hl2 => ?_⟩
        rcases List.mem_append.mp hl1 with h | h
        · exact blockNeClause_disjoint (hSS (u := (i, j)) (v := (⟨i.val + 1, by omega⟩, a))
            (by dsimp; omega)) _ _ l₁ h l₂ hl2
        · exact blockNeClause_disjoint (fun t₁ t₂ hEq => hSP _ _ t₂ t₁ hEq.symm) _ _ l₁ h l₂ hl2
      · refine List.nodup_append.mpr ⟨List.nodup_append.mpr
            ⟨List.nodup_append.mpr ⟨blockNeClause_nodup (hinjS _) _,
              blockNeClause_nodup (hinjP _) _, blockNeClause_disjoint (hSP _ _) _ _⟩,
            blockNeClause_nodup (hinjS _) _, fun l₁ hl1 l₂ hl2 => ?_⟩,
          blockNeClause_nodup (hinjP _) _, fun l₁ hl1 l₂ hl2 => ?_⟩
        · rcases List.mem_append.mp hl1 with h | h
          · exact blockNeClause_disjoint (hSS (u := (i, j)) (v := (⟨i.val + 1, by omega⟩, a))
              (by dsimp; omega)) _ _ l₁ h l₂ hl2
          · exact blockNeClause_disjoint (fun t₁ t₂ hEq => hSP _ _ t₂ t₁ hEq.symm) _ _ l₁ h l₂ hl2
        · rcases List.mem_append.mp hl1 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact blockNeClause_disjoint (hSP _ _) _ _ l₁ h1 l₂ hl2
            · exact blockNeClause_disjoint (hPP (u := (⟨i.val + 1, by omega⟩, a))
                (v := (⟨i.val + 2, by omega⟩, b)) (by dsimp; omega)) _ _ l₁ h2 l₂ hl2
          · exact blockNeClause_disjoint (hSP _ _) _ _ l₁ h3 l₂ hl2
    · simp at hi
  · split_ifs at h5 with hn2
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h5
      rcases h5 with ⟨j, a, v, _, rfl⟩
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨blockNeClause_nodup (hinjS _) _,
            blockNeClause_nodup (hinjP _) _, blockNeClause_disjoint (hSP _ _) _ _⟩,
          blockNeClause_nodup (hinjS _) _, fun l₁ hl1 l₂ hl2 => ?_⟩
      rcases List.mem_append.mp hl1 with h | h
      · exact blockNeClause_disjoint (hSS (u := (⟨n - 2, by omega⟩, j))
          (v := (⟨n - 1, by omega⟩, a)) (by dsimp; omega)) _ _ l₁ h l₂ hl2
      · exact blockNeClause_disjoint (fun t₁ t₂ hEq => hSP _ _ t₂ t₁ hEq.symm) _ _ l₁ h l₂ hl2
    · simp at h5

/-! ## Lemma 2 (`main.tex:811-835`): `F`-NS degree lower bound for `soplCNF` over ANY field -/

private def mapDT {α β γ : Type*} (e : α → β) : DecisionTree α γ → DecisionTree β γ
  | DecisionTree.leaf c => DecisionTree.leaf c
  | DecisionTree.node a l r => DecisionTree.node (e a) (mapDT e l) (mapDT e r)

private theorem eval_mapDT {α β γ : Type*} (e : α → β) (T : DecisionTree α γ) (x : β → Bool) :
    (mapDT e T).eval x = T.eval (x ∘ e) := by
  induction T with
  | leaf c => rfl
  | node a l r ihl ihr =>
    simp only [mapDT, DecisionTree.eval_node, Function.comp_apply, ihl, ihr]

private theorem depth_mapDT {α β γ : Type*} (e : α → β) (T : DecisionTree α γ) :
    (mapDT e T).depth = T.depth := by
  induction T with
  | leaf c => rfl
  | node a l r ihl ihr => simp [mapDT, DecisionTree.depth_node, ihl, ihr]

/-- **Lemma 2 (`main.tex:811-835`)**: Over ANY field `K`, `soplCNF n` requires `K`-Nullstellensatz
degree `Ω(n^{1/6} / log n)`. Concretely, for any `m ≥ 2` with `m ^ 3 ≤ n`, letting
`D := 24 * ptrBits m * d + 52 * ptrBits m`, if `2 * D + 4 * ptrBits m + 6 ≤ m` and
`triNum (D + 4 * finBits m + 2) ≤ m - 1`, then `soplCNF n` has no degree-`d` `K`-NS refutation. -/
public theorem lemma_fns_lb_sopl (K : Type*) [Field K] {n m d : ℕ} [NeZero n]
    (hm2 : 2 ≤ m) (hm3 : m ^ 3 ≤ n)
    (hsod : 2 * (24 * ptrBits m * d + 52 * ptrBits m) + 4 * ptrBits m + 6 ≤ m)
    (hsol : triNum ((24 * ptrBits m * d + 52 * ptrBits m) + 4 * finBits m + 2) ≤ m - 1) :
    ¬ NS.RefutableInDegree
        ((soplCNF n).toBoolPolys K ++ Algebraic.boolAxioms (GridVar n) K) d := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m ^ 3) := ⟨by positivity⟩
  let φ_both : CNF (SoDVar m ⊕ LineVar m) :=
    (sodCNF m).relabel Sum.inl ++ (solCNF m).relabel Sum.inr
  have hunsat_both : ¬ φ_both.Satisfiable := by
    rintro ⟨x, hx⟩
    rw [CNF.eval_eq_true_iff] at hx
    apply not_satisfiable_sodCNF m
    refine ⟨x ∘ Sum.inl, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    have hmem : c.relabel Sum.inl ∈ φ_both :=
      List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hev := hx _ hmem
    simpa [Clause.eval, Clause.relabel, Literal.eval] using hev
  -- Lift `sodCNF_self_ptrFormulation m` and `solCNF_self_ptrFormulation m` to `φ_both`.
  obtain ⟨F₁, hF₁⟩ := sodCNF_self_ptrFormulation m
  obtain ⟨F₂, hF₂⟩ := solCNF_self_ptrFormulation m
  have heval_mapDT := @eval_mapDT
  have hdepth_mapDT := @depth_mapDT
  let idxL (i : Fin (sodCNF m).length) : Fin φ_both.length :=
    ⟨i.val, by simp [φ_both, CNF.relabel]; omega⟩
  let idxR (i : Fin (solCNF m).length) : Fin φ_both.length :=
    ⟨(sodCNF m).length + i.val, by simp [φ_both, CNF.relabel]⟩
  have hgetL : ∀ (i : Fin (sodCNF m).length) (x : SoDVar m ⊕ LineVar m → Bool),
      (φ_both.get (idxL i)).eval x = ((sodCNF m).get i).eval (x ∘ Sum.inl) := by
    intro i x
    have h1 : φ_both.get (idxL i) = ((sodCNF m).get i).relabel Sum.inl := by
      simp only [List.get_eq_getElem, φ_both, idxL, CNF.relabel, List.getElem_append_left
        (show i.val < ((sodCNF m).map (Clause.relabel Sum.inl)).length by simp), List.getElem_map]
    rw [h1]
    simp only [Clause.eval, Clause.relabel, List.any_map]
    rfl
  have hgetR : ∀ (i : Fin (solCNF m).length) (x : SoDVar m ⊕ LineVar m → Bool),
      (φ_both.get (idxR i)).eval x = ((solCNF m).get i).eval (x ∘ Sum.inr) := by
    intro i x
    have h1 : φ_both.get (idxR i) = ((solCNF m).get i).relabel Sum.inr := by
      simp only [List.get_eq_getElem, φ_both, idxR, CNF.relabel]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [h1]
    simp only [Clause.eval, Clause.relabel, List.any_map]
    rfl
  let F₁' : SoDPtrFormulation (searchProblemOfCNF φ_both hunsat_both) m := {
    succ := fun u => mapDT Sum.inl (F₁.succ u)
    sol := fun u => (mapDT Sum.inl (F₁.sol u)).map idxL
    correct := fun x u hu => by
      change (φ_both.get ((DecisionTree.map idxL (mapDT Sum.inl (F₁.sol u))).eval x)).eval x = false
      rw [DecisionTree.eval_map, heval_mapDT, hgetL]
      exact F₁.correct (x ∘ Sum.inl) u (by simpa only [heval_mapDT] using hu)
  }
  let F₂' : LinePtrFormulation (searchProblemOfCNF φ_both hunsat_both) m false := {
    succ := fun v => mapDT Sum.inr (F₂.succ v)
    pred := fun v => mapDT Sum.inr (F₂.pred v)
    sol := fun v => (mapDT Sum.inr (F₂.sol v)).map idxR
    correct := fun x v hv => by
      change (φ_both.get ((DecisionTree.map idxR (mapDT Sum.inr (F₂.sol v))).eval x)).eval x = false
      rw [DecisionTree.eval_map, heval_mapDT, hgetR]
      refine F₂.correct (x ∘ Sum.inr) v ?_
      change solRel _ v at hv ⊢
      convert hv using 1
      funext ⟨b, w, t⟩; cases b <;> simp [heval_mapDT]
  }
  have hfb_le : finBits m ≤ ptrBits m := Nat.clog_mono_right 2 (Nat.le_succ m)
  have hF₁'_d : F₁'.HasDepth (4 * ptrBits m) :=
    ⟨fun u => by rw [show (F₁'.succ u).depth = (F₁.succ u).depth from hdepth_mapDT _ _]
                 exact le_trans (hF₁.1 u) (by omega),
     fun u => by rw [show (F₁'.sol u).depth = (F₁.sol u).depth by
                   simp [F₁', DecisionTree.depth_map, hdepth_mapDT]]
                 exact le_trans (hF₁.2 u) (by omega)⟩
  have hF₂'_d : F₂'.HasDepth (4 * ptrBits m) :=
    ⟨fun v => by rw [show (F₂'.succ v).depth = (F₂.succ v).depth from hdepth_mapDT _ _]
                 exact le_trans (hF₂.1 v) (by omega),
     fun v => by rw [show (F₂'.pred v).depth = (F₂.pred v).depth from hdepth_mapDT _ _]
                 exact le_trans (hF₂.2.1 v) (by omega),
     fun v => by rw [show (F₂'.sol v).depth = (F₂.sol v).depth by
                   simp [F₂', DecisionTree.depth_map, hdepth_mapDT]]
                 exact le_trans (hF₂.2.2 v) (by omega)⟩
  -- Collapse `SoD_m + SoL_m → SoPL_{m^3}` and pad to `SoPL_n`.
  have : NeZero (max m m ^ 3) := ⟨by positivity⟩
  obtain ⟨F_sopl3, hF_sopl3⟩ := theorem_collapse_sod_sol F₁' F₂' hF₁'_d hF₂'_d
  have hF_sopl3' : F_sopl3.HasDepth (24 * ptrBits m) := by
    have : 6 * max (4 * ptrBits m) (4 * ptrBits m) = 24 * ptrBits m := by omega
    rw [← this]; exact hF_sopl3
  have hm3_eq : (max m m) ^ 3 = m ^ 3 := by simp
  obtain ⟨F_soplN, hF_soplN⟩ :=
    soplGridPtrFormulation_pad (L := (max m m) ^ 3) (M := n) (by simpa [hm3_eq] using hm3)
      F_sopl3 hF_sopl3'
  obtain ⟨F_cnf, hF_cnf⟩ := gridPtr_to_soplCNF_formulation F_soplN hF_soplN
  have hw_both : ∀ c ∈ φ_both, c.length ≤ 4 * ptrBits m := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨c₀, hc₀, rfl⟩
      have := sodCNF_width_le m hc₀
      simp only [Clause.relabel, List.length_map]; omega
    · rcases List.mem_map.mp h2 with ⟨c₀, hc₀, rfl⟩
      have := solCNF_width_le m hc₀
      simp only [Clause.relabel, List.length_map]; omega
  intro href
  have hpull := fns_pullback_of_formulation K hunsat_both (not_satisfiable_soplCNF n)
    F_cnf hF_cnf hw_both href
  have hD_eq : 24 * ptrBits m * d + 2 * (24 * ptrBits m) + 4 * ptrBits m =
      24 * ptrBits m * d + 52 * ptrBits m := by ring
  rw [hD_eq] at hpull
  set D := 24 * ptrBits m * d + 52 * ptrBits m
  have h1_sod : ¬ NS.RefutableInDegree
      ((sodCNF m).toBoolPolys K ++ Algebraic.boolAxioms (SoDVar m) K) D := by
    have haux : ∀ (k : ℕ) [NeZero k], 2 ≤ k → 2 * D + 4 * ptrBits k + 6 ≤ k →
        ¬ NS.RefutableInDegree
            ((sodCNF k).toBoolPolys K ++ Algebraic.boolAxioms (SoDVar k) K) D := by
      intro k _ hk2 hk
      cases k with
      | zero => omega
      | succ r => exact sodCNF_not_ns_refutable K r D (by omega) hk
    exact haux m hm2 hsod
  have h2_sol : ¬ NS.RefutableInDegree
      ((solCNF m).toBoolPolys K ++ Algebraic.boolAxioms (LineVar m) K) D :=
    solCNF_not_ns_refutable K m D (D + 4 * finBits m + 2) (by omega) hsol le_rfl
  exact claim_meet h1_sod h2_sol hpull

/-! ## Theorem 2 (`thm:revres-ns`, `main.tex:333-336`): `RevRes` vs. `F`-NS and `ε`-NS -/

/-- **Theorem 2 (`thm:revres-ns`, `main.tex:333-336`)**: The constant-width (`≤ 8`), polynomial-size
CNF family `sparseSoPLCNF n` admits a constant-width (`≤ 40`), polynomial-size `RevRes` refutation,
yet requires:
1. `n^{Ω(1)}` `K`-Nullstellensatz degree over EVERY field `K`;
2. `Ω(√n / log n)` `(1/2)`-approximate Nullstellensatz degree over `ℝ`. -/
public theorem theorem_revres_vs_ns (n : ℕ) [NeZero n] :
    (∀ c ∈ sparseSoPLCNF n, c.length ≤ 8) ∧
    Fintype.card (SparseSoPLVar n) ≤ 16 * n ^ 3 * ptrBits n ∧
    (∃ π : RevResDeriv (SparseSoPLVar n),
      π.IsRefutation (sparseSoPLCNF n) ∧ π.width ≤ 40 ∧
      π.size ≤ 500 * (dagGridDim n + 1) ^ 8 * 81 * 2 ^ 80) ∧
    (∀ (K : Type*) [Field K] (m d : ℕ), 2 ≤ m → m ^ 3 ≤ n →
      let d' := 2 * ptrBits n * d + 4 * ptrBits n
      let D := 24 * ptrBits m * d' + 52 * ptrBits m
      2 * D + 4 * ptrBits m + 6 ≤ m →
      triNum (D + 4 * finBits m + 2) ≤ m - 1 →
      ¬ NS.RefutableInDegree
          ((sparseSoPLCNF n).toBoolPolys K ++ Algebraic.boolAxioms (SparseSoPLVar n) K) d) ∧
    (∀ (d : ℕ) (π : EpsNSRefutation (sparseSoPLCNF n) (1 / 2)),
      π.HasDegree d →
      n ≤ 1536 * (2 * ptrBits n * d + 4 * ptrBits n) ^ 2 +
          16 * (2 * ptrBits n * d + 4 * ptrBits n) + 4) := by
  refine ⟨fun c hc => sparseSoPLCNF_width_le n hc, card_sparseSoPLVar_le n,
    sparseSoPLCNF_revres_upper_bound n, ?_, ?_⟩
  · intro K _ m d hm2 hm3 d' D hsod hsol href
    exact lemma_fns_lb_sopl K hm2 hm3 hsod hsol (sparseSoPLCNF_fns_pullback K href)
  · intro d π hd
    obtain ⟨π', hd'⟩ := sparseSoPLCNF_eps_ns_pullback π hd
    exact lemma_apx_ns_sopl π' hd'

end

end Papers.arxiv_2205_02168
