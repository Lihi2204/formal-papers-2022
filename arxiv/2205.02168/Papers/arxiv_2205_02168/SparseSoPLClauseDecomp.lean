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
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.SparseSoPL
public import Papers.arxiv_2205_02168.SparseSoPLPullbackBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Disjoint Clause Decomposition of `sparseSoPLCNF n` into `soplCNF n` (Section 4.3)

Proves `sparseSoPLCNF_clause_decomp`: over any commutative ring `R`, every clause of
`sparseSoPLCNF n` pulls back along `embedSoPLToSparse n` to an exact sum of `soplCNF n` clauses
over a `Finset` of indices.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## Shared evaluation, arithmetic, and clause-sum helpers -/

private theorem eval_toBoolPoly_eq_ite {V R : Type*} [CommRing R] (x : V → Bool) (c : Clause V)
    {P : Prop} [Decidable P] (hiff : c.eval x = false ↔ P) :
    MvPolynomial.eval (bitPoint x) (c.toBoolPoly R) = if P then 1 else 0 := by
  rw [Clause.eval_toBoolPoly]
  cases hc : c.eval x
  · simp [hiff.mp hc]
  · simp [show ¬ P from fun hp => Bool.false_ne_true ((hiff.mpr hp).symm.trans hc)]

private theorem eval_toBoolPoly_eq_ite_not {V R : Type*} [CommRing R] (x : V → Bool) (c : Clause V)
    {P : Prop} [Decidable P] (hiff : c.eval x = false ↔ ¬ P) :
    MvPolynomial.eval (bitPoint x) (c.toBoolPoly R) = if P then 0 else 1 := by
  rw [Clause.eval_toBoolPoly]
  cases hc : c.eval x
  · simp [hiff.mp hc]
  · have hP : P := by
      by_contra hnP
      exact Bool.false_ne_true ((hiff.mpr hnP).symm.trans hc)
    simp [hP]

private theorem div_succ_of_mod_zero {a m : ℕ} (hm : 0 < m) (hmod : (a + 1) % m = 0) :
    (a + 1) / m = a / m + 1 := by
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod (a + 1) m
  have hlt := Nat.mod_lt a hm
  rw [hmod, add_zero] at h2
  have hgt : a / m < (a + 1) / m := by
    by_contra hge
    have : m * ((a + 1) / m) ≤ m * (a / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
    omega
  have hle : (a + 1) / m ≤ a / m + 1 := by
    by_contra hgt'
    have hmul : m * (a / m + 2) ≤ m * ((a + 1) / m) := Nat.mul_le_mul_left m (by omega)
    have hexp : m * (a / m + 2) = m * (a / m) + 2 * m := by ring
    omega
  omega

private theorem mod_of_succ_mod_zero {a m : ℕ} (hm : 0 < m) (hmod : (a + 1) % m = 0) :
    a % m = m - 1 := by
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod (a + 1) m
  have hd := div_succ_of_mod_zero hm hmod
  rw [hmod, add_zero, hd, mul_add, mul_one] at h2
  omega

private def soplOutVals (n : ℕ) : List ℕ :=
  0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)

private theorem soplOutVals_nodup (n : ℕ) : (soplOutVals n).Nodup := by
  rw [soplOutVals, List.nodup_cons]
  exact ⟨by simp, (List.nodup_range).filter _⟩

private theorem soplOutVals_lt {n w : ℕ} (hw : w ∈ soplOutVals n) : w < 2 ^ ptrBits n := by
  simp only [soplOutVals, List.mem_cons, List.mem_filter, List.mem_range] at hw
  rcases hw with rfl | ⟨hlt, _⟩
  · exact Nat.two_pow_pos _
  · exact hlt

private theorem outVals_sum_eq (R : Type*) [CommRing R] (n : ℕ)
    (u : Fin n × Fin n) (x : GridVar n → Bool) :
    ((soplOutVals n).map fun w =>
      MvPolynomial.eval (bitPoint x) ((blockNeClause (gridSuccVar u) w).toBoolPoly R)).sum =
    if (gridSucc x u).isSome then 0 else 1 := by
  set raw := decodeNat (fun t => x (gridSuccVar u t))
  have hraw_lt : raw < 2 ^ ptrBits n := decodeNat_lt _
  have hgen : ∀ (L : List ℕ), L.Nodup → (∀ w ∈ L, w < 2 ^ ptrBits n) →
      (L.map fun w => MvPolynomial.eval (bitPoint x)
        ((blockNeClause (gridSuccVar u) w).toBoolPoly R)).sum =
      if raw ∈ L then 1 else 0 := by
    intro L hndL hltL
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hndL
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      rw [ih hndL.2 (fun w hw => hltL w (List.mem_cons_of_mem a hw)), Clause.eval_toBoolPoly]
      have ha_lt := hltL a List.mem_cons_self
      have heq_a : (blockNeClause (gridSuccVar u) a).eval x = false ↔ raw = a := by
        rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, ← decodeNat_eq_iff _ ha_lt]
      by_cases hEq : raw = a
      · have hf := heq_a.mpr hEq
        simp [hf, hEq, hndL.1]
      · have ht : (blockNeClause (gridSuccVar u) a).eval x = true :=
          Bool.eq_true_of_not_eq_false (fun h => hEq (heq_a.mp h))
        simp [ht, hEq]
  rw [hgen (soplOutVals n) (soplOutVals_nodup n) (fun _ hw => soplOutVals_lt hw)]
  have hmem_iff : raw ∈ soplOutVals n ↔ ¬ (gridSucc x u).isSome := by
    simp only [soplOutVals, List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq,
      gridSucc_eq_decodeOpt, decodeOpt_eq_dite]
    split_ifs with hcond
    · simp only [Option.isSome_some, not_true_eq_false, iff_false]
      simp only [raw, gridSuccVar_apply] at hcond ⊢; omega
    · simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, iff_true, hraw_lt,
        true_and]
      simp only [raw, gridSuccVar_apply] at hcond ⊢; omega
  by_cases hs : (gridSucc x u).isSome
  · have hnm : raw ∉ soplOutVals n := mt hmem_iff.mp (not_not.mpr hs)
    simp [hnm, hs]
  · have hm : raw ∈ soplOutVals n := hmem_iff.mpr hs
    simp [hm, hs]

private theorem badPred_sum_eq (R : Type*) [CommRing R] (n : ℕ)
    (u : Fin n × Fin n) (a : Fin n) (x : GridVar n → Bool) :
    (((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
      MvPolynomial.eval (bitPoint x) ((blockNeClause (gridPredVar u) w).toBoolPoly R)).sum =
    if gridPred x u = some a then 0 else 1 := by
  set raw := decodeNat (fun t => x (gridPredVar u t))
  have hraw_lt : raw < 2 ^ ptrBits n := decodeNat_lt _
  have hgen : ∀ (L : List ℕ), L.Nodup → (∀ w ∈ L, w < 2 ^ ptrBits n) →
      (L.map fun w => MvPolynomial.eval (bitPoint x)
        ((blockNeClause (gridPredVar u) w).toBoolPoly R)).sum =
      if raw ∈ L then 1 else 0 := by
    intro L hndL hltL
    induction L with
    | nil => simp
    | cons w tl ih =>
      rw [List.nodup_cons] at hndL
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      rw [ih hndL.2 (fun z hz => hltL z (List.mem_cons_of_mem w hz)), Clause.eval_toBoolPoly]
      have hw_lt := hltL w List.mem_cons_self
      have heq_w : (blockNeClause (gridPredVar u) w).eval x = false ↔ raw = w := by
        rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, ← decodeNat_eq_iff _ hw_lt]
      by_cases hEq : raw = w
      · have hf := heq_w.mpr hEq
        simp [hf, hEq, hndL.1]
      · have ht : (blockNeClause (gridPredVar u) w).eval x = true :=
          Bool.eq_true_of_not_eq_false (fun h => hEq (heq_w.mp h))
        simp [ht, hEq]
  rw [hgen _ (List.nodup_range.filter _)
    (fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1)]
  have hmem_iff : raw ∈ (List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1) ↔
      gridPred x u ≠ some a := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, gridPred_eq_decodeOpt, ne_eq,
      decodeOpt_eq_some_iff]
    exact ⟨fun h => h.2, fun h => ⟨hraw_lt, h⟩⟩
  by_cases hp : gridPred x u = some a
  · rw [ite_eq_right (mt hmem_iff.mp (not_not.mpr hp)), ite_eq_left hp]
  · rw [ite_eq_left (hmem_iff.mpr hp), ite_eq_right hp]

private theorem notAct_sum_eq (R : Type*) [CommRing R] (n : ℕ)
    (i a : Fin n) (hi : i.val + 1 < n) (x : GridVar n → Bool)
    [Decidable (gridActive x (i, a))] :
    ((soplOutVals n).map fun w => MvPolynomial.eval (bitPoint x)
      ((blockNeClause (gridSuccVar (i, a)) w).toBoolPoly R)).sum +
    ((List.finRange n).flatMap fun k =>
      ((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
        MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridSuccVar (i, a)) (k.val + 1) ++
            blockNeClause (gridPredVar (⟨i.val + 1, hi⟩, k)) w).toBoolPoly R)).sum =
    if gridActive x (i, a) then 0 else 1 := by
  rw [outVals_sum_eq, list_sum_flatMap_ring]
  have hinner : ∀ k : Fin n,
      (((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
        MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridSuccVar (i, a)) (k.val + 1) ++
            blockNeClause (gridPredVar (⟨i.val + 1, hi⟩, k)) w).toBoolPoly R)).sum =
      (if gridSucc x (i, a) = some k then 1 else 0) *
        if gridPred x (⟨i.val + 1, hi⟩, k) = some a then 0 else 1 := by
    intro k
    have hmul_list : ∀ (ws : List ℕ),
        (ws.map fun w => MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridSuccVar (i, a)) (k.val + 1) ++
            blockNeClause (gridPredVar (⟨i.val + 1, hi⟩, k)) w).toBoolPoly R)).sum =
        MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridSuccVar (i, a)) (k.val + 1)).toBoolPoly R) *
        (ws.map fun w => MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridPredVar (⟨i.val + 1, hi⟩, k)) w).toBoolPoly R)).sum := by
      intro ws
      induction ws with
      | nil => simp
      | cons w tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add]
        congr 1; rw [Clause.toBoolPoly_append, map_mul]
    rw [hmul_list, badPred_sum_eq, show MvPolynomial.eval (bitPoint x)
      ((blockNeClause (gridSuccVar (i, a)) (k.val + 1)).toBoolPoly R) =
      if gridSucc x (i, a) = some k then 1 else 0 from eval_blockEqPoly_gridSucc (i, a) k x]
  simp_rw [hinner]
  rw [← Fin.sum_univ_def]
  have hact_iff : gridActive x (i, a) ↔
      ∃ k : Fin n, gridSucc x (i, a) = some k ∧ gridPred x (⟨i.val + 1, hi⟩, k) = some a := by
    simp only [gridActive_iff]; simp only [hi, ↓reduceDIte]
  cases hs : gridSucc x (i, a) with
  | none =>
    have hna : ¬ gridActive x (i, a) := by rw [hact_iff]; rintro ⟨k, hk, _⟩; simp [hs] at hk
    simp [hna]
  | some k =>
    have hact_k : gridActive x (i, a) ↔ gridPred x (⟨i.val + 1, hi⟩, k) = some a := by
      rw [hact_iff]; simp [hs]
    simp only [Option.isSome_some, ↓reduceIte, zero_add, Option.some.injEq]
    rw [Finset.sum_eq_single k]
    · by_cases hp : gridPred x (⟨i.val + 1, hi⟩, k) = some a
      · simp [hp, hact_k.mpr hp]
      · simp [hp, show ¬ gridActive x (i, a) from mt hact_k.mp hp]
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot

private theorem sat_empty_decomp (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (c0 : Clause (SparseSoPLVar n))
    (hsat : ∀ x : GridVar n → Bool, c0.eval (embedSoPLToSparse n x) = true) :
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) (c0.toBoolPoly R) =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) :=
  ⟨∅, fun x => by simp [Clause.eval_toBoolPoly, hsat x]⟩

private theorem eval_bn_succ_false (n : ℕ) [NeZero n]
    (u : Fin (dagRows n) × Fin (dagCols n)) {v : ℕ} (hv : v < 4) (x : GridVar n → Bool) :
    (blockNeClause (sparseSoPLSuccVar u) v).eval (embedSoPLToSparse n x) = false ↔
      embedSoPLSuccRaw n x u = v := by
  rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, ← decodeNat_eq_iff _ (by omega),
    decodeNat_embedSucc]

private theorem eval_bn_pred_false (n : ℕ) [NeZero n]
    (u : Fin (dagRows n) × Fin (dagCols n)) {v : ℕ} (hv : v < 4) (x : GridVar n → Bool) :
    (blockNeClause (sparseSoPLPredVar u) v).eval (embedSoPLToSparse n x) = false ↔
      embedSoPLPredRaw n x u = v := by
  rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, ← decodeNat_eq_iff _ (by omega),
    decodeNat_embedPred]

private theorem clause_append_eval_false {V : Type*} (c₁ c₂ : Clause V) (x : V → Bool) :
    (c₁ ++ c₂).eval x = false ↔ c₁.eval x = false ∧ c₂.eval x = false := by
  rw [← Bool.not_eq_true, ← Bool.not_eq_true, ← Bool.not_eq_true]
  simp only [Clause.eval_eq_true_iff, List.mem_append]
  constructor
  · intro h
    exact ⟨fun ⟨l, hl, hx⟩ => h ⟨l, Or.inl hl, hx⟩, fun ⟨l, hl, hx⟩ => h ⟨l, Or.inr hl, hx⟩⟩
  · rintro ⟨h1, h2⟩ ⟨l, hl | hl, hx⟩
    · exact h1 ⟨l, hl, hx⟩
    · exact h2 ⟨l, hl, hx⟩

/-! ## Case 1: `sinkClauses` -/

private theorem decomp_sink (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (col : Fin (dagCols n)) (d : Fin 2) :
    let lastR : Fin (dagRows n) :=
      ⟨dagRows n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne (dagRows n))) zero_lt_one⟩
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x))
          ((blockNeClause (sparseSoPLSuccVar (lastR, col)) (d.val + 1)).toBoolPoly R) =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) := by
  classical
  intro lastR
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  by_cases hcond : dagColM col = 0 ∧ d.val = 0
  · let L : List (Clause (GridVar n)) :=
      (List.finRange n).map fun k => soplActiveSinkClause n (dagColA col) k
    have hLnd : L.Nodup := (List.nodup_finRange n).map_on fun k₁ _ k₂ _ heq => by
      have hlt1 : k₁.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
      have hlt2 : k₂.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
      exact Fin.ext (by have := blockNeClause_inj _ hlt1 hlt2 heq; omega)
    have hLsub : ∀ c' ∈ L, c' ∈ soplCNF n := fun c' hc' => by
      rcases List.mem_map.mp hc' with ⟨k, _, rfl⟩
      simp only [soplCNF_eq_append]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨dagColA col, k, rfl⟩)))
    obtain ⟨S, hS⟩ := exists_finset_sum_soplCNF R n L hLnd hLsub
    refine ⟨S, fun x => ?_⟩
    rw [← hS x]
    simp only [L, List.map_map, Function.comp_def, soplActiveSinkClause_eq_blockNeClause]
    have hsum_k :
        ((List.finRange n).map fun k => MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridSuccVar (last, dagColA col)) (k.val + 1)).toBoolPoly R)).sum =
        if (gridSucc x (last, dagColA col)).isSome then 1 else 0 := by
      rw [← Fin.sum_univ_def]
      have hterm : ∀ k : Fin n,
          MvPolynomial.eval (bitPoint x)
            ((blockNeClause (gridSuccVar (last, dagColA col)) (k.val + 1)).toBoolPoly R) =
          if gridSucc x (last, dagColA col) = some k then 1 else 0 :=
        fun k => eval_blockEqPoly_gridSucc (last, dagColA col) k x
      simp_rw [hterm]
      cases hs : gridSucc x (last, dagColA col) with
      | none => simp
      | some k =>
        simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [hsum_k]
    refine eval_toBoolPoly_eq_ite _ _ ?_
    rw [eval_bn_succ_false n (lastR, col) (by omega)]
    simp only [embedSoPLSuccRaw_eq_dite]
    have hnl : ¬ lastR.val + 1 < dagRows n := by dsimp [lastR]; omega
    simp only [hnl, ↓reduceDIte, hcond.1, hcond.2, true_and]
    cases (gridSucc x (last, dagColA col)).isSome <;> simp
  · refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
    rw [eval_bn_succ_false n (lastR, col) (by omega)] at hf
    simp only [embedSoPLSuccRaw_eq_dite] at hf
    have hnl : ¬ lastR.val + 1 < dagRows n := by dsimp [lastR]; omega
    simp only [hnl, ↓reduceDIte] at hf
    split_ifs at hf with hm
    exact hcond ⟨hm.1, by omega⟩

/-! ## Case 2: `srcClauses` -/

private theorem decomp_src (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    {c : Clause (SparseSoPLVar n)}
    (hc :
      let zR : Fin (dagRows n) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (dagRows n))⟩
      let zC : Fin (dagCols n) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (dagCols n))⟩
      c ∈ if h1 : 1 < dagRows n then
        ((badSuccVals n (zR, zC)).map fun v =>
          blockNeClause (sparseSoPLSuccVar (zR, zC)) v) ++
        ((List.finRange 2).flatMap fun d =>
          match dagSuccTarget n (zR, zC) d with
          | none => []
          | some c' =>
            (badPredVals n (⟨1, h1⟩, c') zC).map fun w =>
              blockNeClause (sparseSoPLSuccVar (zR, zC)) (d.val + 1) ++
              blockNeClause (sparseSoPLPredVar (⟨1, h1⟩, c')) w)
      else ([0, 3].map fun v => blockNeClause (sparseSoPLSuccVar (zR, zC)) v)) :
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) (c.toBoolPoly R) =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
  have hc0 : 0 < dagCols n := Nat.pos_of_ne_zero (NeZero.ne (dagCols n))
  let zR : Fin (dagRows n) := ⟨0, hr0⟩
  let zC : Fin (dagCols n) := ⟨0, hc0⟩
  let z : Fin n := ⟨0, hn⟩
  have h0_mod : zR.val % (2 * soplDagBits n) = 0 := by simp [zR]
  have h0_colA : dagColA zC = z := Fin.ext (by simp [dagColA_eq_mk, zC, z])
  have h0_colM : dagColM zC = 0 := by simp [dagColM_eq_mod, zC]
  have hsrc_zero : ∀ x : GridVar n → Bool,
      embedSoPLSuccRaw n x (zR, zC) = 0 ↔ ¬ gridActive x (z, z) := fun x => by
    have h := embed_rawSucc_zero_iff n x zR zC h0_mod h0_colM
    have h1 : (⟨zR.val / (2 * soplDagBits n), by
        dsimp only [zR]; simp only [Nat.zero_div]; exact hn⟩ : Fin n) = z :=
      Fin.ext (by simp [zR, z])
    simpa [h1, h0_colA] using h
  let Lsrc : List (Clause (GridVar n)) :=
    ((soplOutVals n).map fun v => blockNeClause (gridSuccVar (z, z)) v) ++
    (if h1 : 1 < n then
      (List.finRange n).flatMap fun k =>
        ((List.range (2 ^ ptrBits n)).filter (· ≠ 1)).map fun v =>
          blockNeClause (gridSuccVar (z, z)) (k.val + 1) ++
          blockNeClause (gridPredVar (⟨1, h1⟩, k)) v
    else [])
  have hLsrc_nd : Lsrc.Nodup := by
    have hnd1 : ((soplOutVals n).map fun v => blockNeClause (gridSuccVar (z, z)) v).Nodup :=
      (soplOutVals_nodup n).map_on fun w₁ hw₁ w₂ hw₂ heq =>
        blockNeClause_inj _ (soplOutVals_lt hw₁) (soplOutVals_lt hw₂) heq
    have hlen1 : ∀ c' ∈ (soplOutVals n).map fun v => blockNeClause (gridSuccVar (z, z)) v,
        c'.length = ptrBits n := fun c' hc' => by
      rcases List.mem_map.mp hc' with ⟨_, _, rfl⟩; exact length_blockNeClause _ _
    by_cases h1 : 1 < n
    · simp only [Lsrc, h1, ↓reduceDIte]
      rw [List.nodup_append]
      refine ⟨hnd1, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ => (List.nodup_range.filter _).map_on fun w₁ hw₁ w₂ hw₂ heq => ?_, ?_⟩
        · have htail := (List.append_right_inj _).mp heq
          exact blockNeClause_inj _ (List.mem_range.mp (List.mem_filter.mp hw₁).1)
            (List.mem_range.mp (List.mem_filter.mp hw₂).1) htail
        · refine (List.nodup_finRange n).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_
          intro c' hc1 hc2
          rcases List.mem_map.mp hc1 with ⟨w₁, _, rfl⟩
          rcases List.mem_map.mp hc2 with ⟨w₂, _, heq⟩
          have hhead := (List.append_inj heq.symm (by simp [length_blockNeClause])).1
          have hlt1 : k₁.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
          have hlt2 : k₂.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
          exact hne (Fin.ext (by have := blockNeClause_inj _ hlt1 hlt2 hhead; omega))
      · intro c1 hc1 c2 hc2 heq
        subst heq
        rcases List.mem_flatMap.mp hc2 with ⟨k, _, hc2'⟩
        rcases List.mem_map.mp hc2' with ⟨w, _, rfl⟩
        have h1' := hlen1 _ hc1
        simp only [List.length_append, length_blockNeClause] at h1'
        have hpb : 0 < ptrBits n := Nat.clog_pos (by decide) (by omega)
        omega
    · simp only [Lsrc, h1, ↓reduceDIte, List.append_nil]; exact hnd1
  have hLsrc_sub : ∀ c' ∈ Lsrc, c' ∈ soplCNF n := fun c' hc' => by
    simp only [soplCNF_eq_append]
    simp only [Lsrc, List.mem_append] at hc' ⊢
    rcases hc' with h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
  have hLsrc_sum : ∀ x : GridVar n → Bool,
      (Lsrc.map fun c' => MvPolynomial.eval (bitPoint x) (c'.toBoolPoly R)).sum =
      if gridActive x (z, z) then 0 else 1 := fun x => by
    dsimp only [Lsrc]
    rw [List.map_append, List.sum_append]
    by_cases h1 : 1 < n
    · simp only [h1, ↓reduceDIte, List.map_map, Function.comp_def, List.map_flatMap]
      have h := notAct_sum_eq R n z z (by dsimp only [z]; exact h1) x
      simpa [z, Function.comp_def, List.map_map] using h
    · simp only [h1, ↓reduceDIte, List.map_nil, List.sum_nil, add_zero, List.map_map,
        Function.comp_def]
      rw [outVals_sum_eq R n (z, z) x]
      simp only [gridActive_iff]
      have hnl : ¬ z.val + 1 < n := by simp [z]; omega
      simp [hnl]
  obtain ⟨Ssrc, hSsrc⟩ := exists_finset_sum_soplCNF R n Lsrc hLsrc_nd hLsrc_sub
  dsimp only at hc
  by_cases h1r : 1 < dagRows n
  · simp only [h1r, ↓reduceDIte, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_finRange, true_and] at hc
    rcases hc with ⟨v, hv_bad, rfl⟩ | ⟨d, hd⟩
    · have hv_lt : v < 4 := List.mem_range.mp (List.mem_filter.mp hv_bad).1
      by_cases hv0 : v = 0
      · subst hv0
        refine ⟨Ssrc, fun x => ?_⟩
        rw [← hSsrc x, hLsrc_sum x]
        exact eval_toBoolPoly_eq_ite_not _ _
          ((eval_bn_succ_false n (zR, zC) (by decide) x).trans (hsrc_zero x))
      · refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
        rw [eval_bn_succ_false n (zR, zC) hv_lt] at hf
        have hle := embedSoPLSuccRaw_le_two n x (zR, zC)
        have hv12 : 0 < v ∧ v ≤ 2 := by omega
        have hsd : sparseSoPLSuccDir (embedSoPLToSparse n x) (zR, zC) =
          some ⟨v - 1, by omega⟩ := by
          simp only [sparseSoPLSuccDir_eq_decodeOpt]
          rw [decodeOpt_eq_some_iff, decodeNat_embedSucc]
          dsimp only; omega
        obtain ⟨c', htg, _⟩ := (embed_edge_matching n x zR h1r zC).1 ⟨v - 1, by omega⟩ hsd
        have hbad := (List.mem_filter.mp hv_bad).2
        simp only [hv12, and_self, ↓reduceDIte] at hbad
        change (dagSuccTarget n (zR, zC) ⟨v - 1, _⟩).isNone = true at hbad
        rw [htg] at hbad
        exact Bool.false_ne_true hbad
    · cases htg : dagSuccTarget n (zR, zC) d with
      | none =>
        dsimp only [zR, zC] at htg
        rw [htg] at hd; simp at hd
      | some c' =>
        rw [htg] at hd
        simp only [List.mem_map] at hd
        rcases hd with ⟨w, hw_bad, rfl⟩
        have hw_lt : w < 4 := List.mem_range.mp (List.mem_filter.mp hw_bad).1
        refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
        rw [clause_append_eval_false, eval_bn_succ_false n _ (by omega),
          eval_bn_pred_false n _ hw_lt] at hf
        have hsd : sparseSoPLSuccDir (embedSoPLToSparse n x) (zR, zC) = some d := by
          simp only [sparseSoPLSuccDir_eq_decodeOpt]; rw [decodeOpt_eq_some_iff,
            decodeNat_embedSucc]; exact hf.1
        obtain ⟨c'', htg', hpred'⟩ := (embed_edge_matching n x zR h1r zC).1 d hsd
        rw [htg] at htg'; injection htg' with hc_eq; subst hc_eq
        simp only [sparseSoPLPred_eq_bind] at hpred'
        cases hpd : sparseSoPLPredDir (embedSoPLToSparse n x) (⟨1, h1r⟩, c') with
        | none => rw [hpd] at hpred'; simp at hpred'
        | some p =>
          rw [hpd, Option.bind_some] at hpred'
          have hraw_p : embedSoPLPredRaw n x (⟨1, h1r⟩, c') = p.val + 1 := by
            simp only [sparseSoPLPredDir_eq_decodeOpt] at hpd
            rwa [decodeOpt_eq_some_iff, decodeNat_embedPred] at hpd
          have hw_eq : w = p.val + 1 := hf.2.symm.trans hraw_p
          have hw12 : 0 < w ∧ w ≤ 2 := by omega
          have hbad := (List.mem_filter.mp hw_bad).2
          simp only [hw12, and_self, ↓reduceDIte, decide_eq_true_eq] at hbad
          have hp_eq : (⟨w - 1, by omega⟩ : Fin 2) = p := Fin.ext (by dsimp only; omega)
          rw [hp_eq] at hbad
          exact hbad hpred'
  · simp only [h1r, ↓reduceDIte, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨v, rfl | rfl, rfl⟩
    · refine ⟨Ssrc, fun x => ?_⟩
      rw [← hSsrc x, hLsrc_sum x]
      exact eval_toBoolPoly_eq_ite_not _ _
        ((eval_bn_succ_false n (zR, zC) (by decide) x).trans (hsrc_zero x))
    · refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
      rw [eval_bn_succ_false n (zR, zC) (by decide)] at hf
      have := embedSoPLSuccRaw_le_two n x (zR, zC); omega

/-! ## Case 3 helpers: non-macro-layer and macro-layer prefix characterizations -/

private theorem noSink_mid_nonzero (n : ℕ) [NeZero n]
    (r : Fin (dagRows n)) (hr1 : r.val + 1 < dagRows n)
    (c0 c1 : Fin (dagCols n)) (d0 p0 : Fin 2) (x : GridVar n → Bool)
    (hnot0 : (r.val + 1) % (2 * soplDagBits n) ≠ 0)
    (hpf : (blockNeClause (sparseSoPLSuccVar (r, c0)) (d0.val + 1) ++
      blockNeClause (sparseSoPLPredVar (⟨r.val + 1, hr1⟩, c1)) (p0.val + 1)).eval
        (embedSoPLToSparse n x) = false) :
    embedSoPLSuccRaw n x (⟨r.val + 1, hr1⟩, c1) ≠ 0 := by
  have hb_pos : 0 < soplDagBits n := by simp only [soplDagBits_eq_max]; omega
  have hb2 : 0 < 2 * soplDagBits n := by omega
  rw [clause_append_eval_false, eval_bn_succ_false n _ (by omega),
    eval_bn_pred_false n _ (by omega)] at hpf
  have hraw_p : embedSoPLPredRaw n x (⟨r.val + 1, hr1⟩, c1) = p0.val + 1 := hpf.2
  have hr2 : r.val + 1 + 1 < dagRows n := by
    simp only [dagRows_eq_mul_add] at hr1 ⊢
    by_contra hge
    have heq : r.val + 1 = (n - 1) * (2 * soplDagBits n) := by omega
    exact hnot0 (by rw [heq, Nat.mul_mod_left])
  have hmod_lt : r.val % (2 * soplDagBits n) + 1 < 2 * soplDagBits n := by
    by_contra hge
    have hm1 := Nat.mod_lt r.val hb2
    have heq : r.val % (2 * soplDagBits n) + 1 = 2 * soplDagBits n := by omega
    have h1 := Nat.div_add_mod r.val (2 * soplDagBits n)
    have hmul : r.val + 1 = (r.val / (2 * soplDagBits n) + 1) * (2 * soplDagBits n) := by nlinarith
    exact hnot0 (by rw [hmul, Nat.mul_mod_left])
  have hdiv_eq : (r.val + 1) / (2 * soplDagBits n) = r.val / (2 * soplDagBits n) := by
    have h1 := Nat.div_add_mod r.val (2 * soplDagBits n)
    have hr1_eq : r.val + 1 = (2 * soplDagBits n) * (r.val / (2 * soplDagBits n)) +
        (r.val % (2 * soplDagBits n) + 1) := by omega
    rw [hr1_eq, Nat.mul_add_div hb2, Nat.div_eq_of_lt hmod_lt, add_zero]
  have hmod_eq : (r.val + 1) % (2 * soplDagBits n) = r.val % (2 * soplDagBits n) + 1 := by
    have h1 := Nat.div_add_mod r.val (2 * soplDagBits n)
    have h2 := Nat.div_add_mod (r.val + 1) (2 * soplDagBits n)
    rw [hdiv_eq] at h2; omega
  simp only [embedSoPLPredRaw_eq_dite] at hraw_p
  have hpos1 : 0 < r.val + 1 := Nat.succ_pos _
  have hsub1 : r.val + 1 - 1 = r.val := Nat.add_sub_cancel r.val 1
  simp only [hpos1, ↓reduceDIte, hsub1] at hraw_p
  simp only [embedSoPLSuccRaw_eq_dite]
  simp only [hr2, ↓reduceDIte]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hi1_lt : r.val / (2 * soplDagBits n) + 1 < n := by
    have : r.val < (n - 1) * (2 * soplDagBits n) := by simp only [dagRows_eq_mul_add] at hr1; omega
    have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : r.val < (2 * soplDagBits n) * (n - 1))
    omega
  have hfin0 : ∀ h, (⟨(r.val + 1) / (2 * soplDagBits n), h⟩ : Fin n) =
      ⟨r.val / (2 * soplDagBits n), by omega⟩ := fun _ => Fin.ext hdiv_eq
  have hfin1 : ∀ h, (⟨(r.val + 1) / (2 * soplDagBits n) + 1, h⟩ : Fin n) =
      ⟨r.val / (2 * soplDagBits n) + 1, hi1_lt⟩ := fun _ => Fin.ext (by dsimp only; omega)
  simp only [hmod_eq, hfin0, hfin1]
  by_cases h1 : r.val % (2 * soplDagBits n) + 1 < soplDagBits n
  · simp only [h1, ↓reduceIte] at hraw_p ⊢
    cases hgs : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, dagColA c1) with
    | none => simp [hgs] at hraw_p
    | some k =>
      simp only [hgs] at hraw_p ⊢
      by_cases hcond : gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1_lt⟩, k) =
          some (dagColA c1) ∧ k.val % 2 ^ (r.val % (2 * soplDagBits n) + 1) = dagColM c1
      · simp only [hcond]
        cases k.val.testBit (r.val % (2 * soplDagBits n) + 1) <;> simp
      · simp only [hcond, ↓reduceIte] at hraw_p; omega
  · by_cases h2 : r.val % (2 * soplDagBits n) + 1 = soplDagBits n
    · simp only [h1, ↓reduceIte] at hraw_p ⊢
      simp only [h2, ↓reduceIte] at hraw_p
      simp only [h2, Nat.sub_self, pow_zero, Nat.div_one]
      cases hgp : gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1_lt⟩, dagColA c1) with
      | none => simp [hgp] at hraw_p
      | some j =>
        simp only [hgp] at hraw_p ⊢
        by_cases hcond : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j) =
            some (dagColA c1) ∧ j.val = dagColM c1
        · simp [hcond]
        · simp only [hcond, ↓reduceIte] at hraw_p; omega
    · simp only [h1, ↓reduceIte] at hraw_p ⊢
      simp only [h2, ↓reduceIte] at hraw_p
      have hs_eq : r.val % (2 * soplDagBits n) + 1 - soplDagBits n =
          r.val % (2 * soplDagBits n) - soplDagBits n + 1 := by omega
      simp only [hs_eq]
      cases hgp : gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1_lt⟩, dagColA c1) with
      | none => simp [hgp] at hraw_p
      | some j =>
        simp only [hgp] at hraw_p ⊢
        by_cases hcond : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j) =
            some (dagColA c1) ∧
            j.val / 2 ^ (r.val % (2 * soplDagBits n) - soplDagBits n + 1) = dagColM c1
        · simp [hcond]
        · simp only [hcond, ↓reduceIte] at hraw_p; omega

private theorem noSink_macro_pre (n : ℕ) [NeZero n]
    (r : Fin (dagRows n)) (hr1 : r.val + 1 < dagRows n)
    (hi1 : r.val / (2 * soplDagBits n) + 1 < n)
    (c0 c1 : Fin (dagCols n)) (d0 p0 : Fin 2)
    (hptg0 : dagPredTarget n (⟨r.val + 1, hr1⟩, c1) p0 = some c0)
    (hmod0 : (r.val + 1) % (2 * soplDagBits n) = 0)
    (x : GridVar n → Bool) :
    (blockNeClause (sparseSoPLSuccVar (r, c0)) (d0.val + 1) ++
      blockNeClause (sparseSoPLPredVar (⟨r.val + 1, hr1⟩, c1)) (p0.val + 1)).eval
        (embedSoPLToSparse n x) = false ↔
      dagColM c1 = 0 ∧
      ∃ j : Fin n,
        gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j) = some (dagColA c1) ∧
        gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1⟩, dagColA c1) = some j ∧
        j.val.testBit (soplDagBits n - 1) = (p0.val != 0) ∧
        d0.val = 0 ∧
        c0 = dagColOf (dagColA c1) (j.val / 2 ^ (soplDagBits n - 1))
          (lt_of_le_of_lt (Nat.div_le_self _ _)
            (lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n))) := by
  have hb_pos : 0 < soplDagBits n := by simp only [soplDagBits_eq_max]; omega
  have hb2 : 0 < 2 * soplDagBits n := by omega
  have hoff_eq : r.val % (2 * soplDagBits n) = 2 * soplDagBits n - 1 :=
    mod_of_succ_mod_zero hb2 hmod0
  have hs_eq : r.val % (2 * soplDagBits n) - soplDagBits n = soplDagBits n - 1 := by omega
  have h1n : ¬ r.val % (2 * soplDagBits n) + 1 < soplDagBits n := by omega
  have h2n : ¬ r.val % (2 * soplDagBits n) + 1 = soplDagBits n := by omega
  have hpos1 : 0 < r.val + 1 := Nat.succ_pos _
  have hsub1 : r.val + 1 - 1 = r.val := Nat.add_sub_cancel r.val 1
  constructor
  · intro hpf
    rw [clause_append_eval_false, eval_bn_succ_false n _ (by omega),
      eval_bn_pred_false n _ (by omega)] at hpf
    have hraw_p : embedSoPLPredRaw n x (⟨r.val + 1, hr1⟩, c1) = p0.val + 1 := hpf.2
    simp only [embedSoPLPredRaw_eq_dite] at hraw_p
    simp only [hpos1, ↓reduceDIte, hsub1, h1n, h2n, ↓reduceIte, hs_eq,
      show soplDagBits n - 1 + 1 = soplDagBits n by omega] at hraw_p
    cases hgp : gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1⟩, dagColA c1) with
    | none => simp [hgp] at hraw_p
    | some j =>
      simp only [hgp] at hraw_p
      by_cases hcond : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j) = some (dagColA c1) ∧
          j.val / 2 ^ soplDagBits n = dagColM c1
      · rw [ite_eq_left hcond] at hraw_p
        have hjdiv0 : j.val / 2 ^ soplDagBits n = 0 :=
          Nat.div_eq_of_lt (lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n))
        have hm1 : dagColM c1 = 0 := by rw [← hcond.2, hjdiv0]
        have hbit_eq : j.val.testBit (soplDagBits n - 1) = (p0.val != 0) := by
          cases hb : j.val.testBit (soplDagBits n - 1)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hraw_p
            have : p0.val = 0 := by omega
            simp [this]
          · simp only [hb, ↓reduceIte] at hraw_p
            have : p0.val = 1 := by omega
            simp [this]
        have hraw_s : embedSoPLSuccRaw n x (r, c0) = d0.val + 1 := hpf.1
        simp only [embedSoPLSuccRaw_eq_dite] at hraw_s
        have hnb : ¬ r.val % (2 * soplDagBits n) < soplDagBits n := by omega
        simp only [hr1, ↓reduceDIte, hnb, ↓reduceIte, hs_eq] at hraw_s
        have hd0_0 : d0.val = 0 := by
          cases hgp0 : gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1⟩, dagColA c0) with
          | none => simp [hgp0] at hraw_s
          | some j' =>
            simp only [hgp0] at hraw_s
            by_cases hc0 : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j') =
                some (dagColA c0) ∧ j'.val / 2 ^ (soplDagBits n - 1) = dagColM c0
            · rw [ite_eq_left hc0] at hraw_s; omega
            · rw [ite_eq_right hc0] at hraw_s; omega
        simp only [dagPredTarget_eq_dite] at hptg0
        simp only [hpos1, ↓reduceDIte, hsub1, h1n, h2n, ↓reduceDIte, hs_eq, hm1,
          mul_zero, zero_add] at hptg0
        have hc0_val : (dagColA c1).val * 2 ^ soplDagBits n + p0.val = c0.val := by
          split_ifs at hptg0 <;> exact congrArg Fin.val (Option.some.inj hptg0)
        have hdiv_bit : j.val / 2 ^ (soplDagBits n - 1) = p0.val := by
          have h := nat_div_two_pow_eq j.val (soplDagBits n - 1)
          rw [show soplDagBits n - 1 + 1 = soplDagBits n by omega, hjdiv0, mul_zero,
            zero_add] at h
          rw [h, hbit_eq]; fin_cases p0 <;> simp
        refine ⟨hm1, j, hcond.1, rfl, hbit_eq, hd0_0, ?_⟩
        apply Fin.ext; simp only [dagColOf_eq_mk]; rw [hdiv_bit, hc0_val]
      · rw [ite_eq_right hcond] at hraw_p; omega
  · rintro ⟨hm1, j, hgs, hgp, hbit_eq, hd0_0, hc0_eq⟩
    rw [clause_append_eval_false, eval_bn_succ_false n _ (by omega),
      eval_bn_pred_false n _ (by omega)]
    have hjdiv0 : j.val / 2 ^ soplDagBits n = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n))
    have hA0 : dagColA c0 = dagColA c1 := by rw [hc0_eq, dagColA_dagColOf]
    have hM0 : dagColM c0 = j.val / 2 ^ (soplDagBits n - 1) := by rw [hc0_eq, dagColM_dagColOf]
    constructor
    · simp only [embedSoPLSuccRaw_eq_dite]
      have hnb : ¬ r.val % (2 * soplDagBits n) < soplDagBits n := by omega
      simp only [hr1, ↓reduceDIte, hnb, ↓reduceIte, hs_eq, hA0, hM0, hd0_0]
      rw [hgp]; dsimp only
      have hc' : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j) = some (dagColA c1) ∧
          j.val / 2 ^ (soplDagBits n - 1) = j.val / 2 ^ (soplDagBits n - 1) := ⟨hgs, rfl⟩
      rw [ite_eq_left hc']
    · simp only [embedSoPLPredRaw_eq_dite]
      simp only [hpos1, ↓reduceDIte, hsub1, h1n, h2n, ↓reduceIte, hs_eq,
        show soplDagBits n - 1 + 1 = soplDagBits n by omega]
      rw [hgp]; dsimp only
      have hc' : gridSucc x (⟨r.val / (2 * soplDagBits n), by omega⟩, j) = some (dagColA c1) ∧
          j.val / 2 ^ soplDagBits n = dagColM c1 := ⟨hgs, by rw [hjdiv0, hm1]⟩
      rw [ite_eq_left hc', hbit_eq]
      fin_cases p0 <;> simp

private theorem noSink_ptg0_c0 (n : ℕ)
    (r : Fin (dagRows n)) (hr1 : r.val + 1 < dagRows n)
    (c0 c1 : Fin (dagCols n)) (p0 : Fin 2)
    (hptg0 : dagPredTarget n (⟨r.val + 1, hr1⟩, c1) p0 = some c0)
    (hmod0 : (r.val + 1) % (2 * soplDagBits n) = 0)
    (hm1 : dagColM c1 = 0) (j : Fin n)
    (hjbit : j.val.testBit (soplDagBits n - 1) = (p0.val != 0)) :
    c0 = dagColOf (dagColA c1) (j.val / 2 ^ (soplDagBits n - 1))
      (lt_of_le_of_lt (Nat.div_le_self _ _)
        (lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n))) := by
  have hb_pos : 0 < soplDagBits n := by simp only [soplDagBits_eq_max]; omega
  have hb2 : 0 < 2 * soplDagBits n := by omega
  have hoff_eq : r.val % (2 * soplDagBits n) = 2 * soplDagBits n - 1 :=
    mod_of_succ_mod_zero hb2 hmod0
  have hs_eq : r.val % (2 * soplDagBits n) - soplDagBits n = soplDagBits n - 1 := by omega
  have h1n : ¬ r.val % (2 * soplDagBits n) + 1 < soplDagBits n := by omega
  have h2n : ¬ r.val % (2 * soplDagBits n) + 1 = soplDagBits n := by omega
  have hpos1 : 0 < r.val + 1 := Nat.succ_pos _
  have hsub1 : r.val + 1 - 1 = r.val := Nat.add_sub_cancel r.val 1
  simp only [dagPredTarget_eq_dite] at hptg0
  simp only [hpos1, ↓reduceDIte, hsub1, h1n, h2n, ↓reduceDIte, hs_eq, hm1,
    mul_zero, zero_add] at hptg0
  have hc0_val : (dagColA c1).val * 2 ^ soplDagBits n + p0.val = c0.val := by
    split_ifs at hptg0 <;> exact congrArg Fin.val (Option.some.inj hptg0)
  have hjdiv0 : j.val / 2 ^ soplDagBits n = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n))
  have hdiv_bit : j.val / 2 ^ (soplDagBits n - 1) = p0.val := by
    have h := nat_div_two_pow_eq j.val (soplDagBits n - 1)
    rw [show soplDagBits n - 1 + 1 = soplDagBits n by omega, hjdiv0, mul_zero, zero_add] at h
    rw [h, hjbit]; fin_cases p0 <;> simp
  apply Fin.ext; simp only [dagColOf_eq_mk]; rw [hdiv_bit, hc0_val]

/-! ## Case 3a: `noSinkClauses` when `r.val + 2 < dagRows n` -/

private theorem decomp_noSink_mid (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (r : Fin (dagRows n)) (hr1 : r.val + 1 < dagRows n) (hr2 : r.val + 2 < dagRows n)
    (c0 c1 : Fin (dagCols n)) (d0 p0 : Fin 2)
    (hptg0 : dagPredTarget n (⟨r.val + 1, hr1⟩, c1) p0 = some c0)
    {c : Clause (SparseSoPLVar n)}
    (hc :
      let r1 : Fin (dagRows n) := ⟨r.val + 1, hr1⟩
      let pre := blockNeClause (sparseSoPLSuccVar (r, c0)) (d0.val + 1) ++
        blockNeClause (sparseSoPLPredVar (r1, c1)) (p0.val + 1)
      c ∈ ((badSuccVals n (r1, c1)).map fun v =>
          pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) v) ++
        ((List.finRange 2).flatMap fun d1 =>
          match dagSuccTarget n (r1, c1) d1 with
          | none => []
          | some c2 =>
            (badPredVals n (⟨r.val + 2, hr2⟩, c2) c1).map fun w =>
              pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) (d1.val + 1) ++
              blockNeClause (sparseSoPLPredVar (⟨r.val + 2, hr2⟩, c2)) w)) :
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) (c.toBoolPoly R) =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hb_pos : 0 < soplDagBits n := by simp only [soplDagBits_eq_max]; omega
  have hb2 : 0 < 2 * soplDagBits n := by omega
  let r1 : Fin (dagRows n) := ⟨r.val + 1, hr1⟩
  let pre := blockNeClause (sparseSoPLSuccVar (r, c0)) (d0.val + 1) ++
    blockNeClause (sparseSoPLPredVar (r1, c1)) (p0.val + 1)
  have hi1 : r.val / (2 * soplDagBits n) + 1 < n := by
    have h1 : r.val < (n - 1) * (2 * soplDagBits n) := by
      simp only [dagRows_eq_mul_add] at hr1; omega
    have h2 : r.val / (2 * soplDagBits n) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  dsimp only at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ⟨v, hv_bad, rfl⟩ | ⟨d1, hd1⟩
  · have hv_lt : v < 4 := List.mem_range.mp (List.mem_filter.mp hv_bad).1
    by_cases hcase : r1.val % (2 * soplDagBits n) = 0 ∧ dagColM c1 = 0 ∧ v = 0 ∧ d0.val = 0
    · rcases hcase with ⟨hmod0, hm1, rfl, hd0_0⟩
      have hdiv1 : (r.val + 1) / (2 * soplDagBits n) = r.val / (2 * soplDagBits n) + 1 :=
        div_succ_of_mod_zero hb2 hmod0
      have hi2 : r.val / (2 * soplDagBits n) + 2 < n := by
        have hr2' : r.val + 1 < (n - 1) * (2 * soplDagBits n) := by
          simp only [dagRows_eq_mul_add] at hr2; omega
        have hlt : (r.val + 1) / (2 * soplDagBits n) < n - 1 :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        omega
      let i : Fin n := ⟨r.val / (2 * soplDagBits n), by omega⟩
      let i1 : Fin n := ⟨r.val / (2 * soplDagBits n) + 1, hi1⟩
      let i2 : Fin n := ⟨r.val / (2 * soplDagBits n) + 2, hi2⟩
      let a := dagColA c1
      let js : List (Fin n) := (List.finRange n).filter fun j =>
        j.val.testBit (soplDagBits n - 1) == (p0.val != 0)
      let Lmid : List (Clause (GridVar n)) :=
        js.flatMap fun j =>
          ((soplOutVals n).map fun w =>
            blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
            blockNeClause (gridSuccVar (i1, a)) w) ++
          ((List.finRange n).flatMap fun k =>
            ((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
              blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
              blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
              blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
              blockNeClause (gridPredVar (i2, k)) w)
      have hLmid_nd : Lmid.Nodup := by
        have hjs_nd : js.Nodup := (List.nodup_finRange n).filter _
        have hpb : 0 < ptrBits n := Nat.clog_pos (by decide) (by omega)
        rw [List.nodup_flatMap]
        refine ⟨fun j _ => ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨(soplOutVals_nodup n).map_on fun w₁ hw₁ w₂ hw₂ heq => ?_, ?_, ?_⟩
          · exact blockNeClause_inj _ (soplOutVals_lt hw₁) (soplOutVals_lt hw₂)
              ((List.append_right_inj _).mp heq)
          · rw [List.nodup_flatMap]
            refine ⟨fun k _ =>
              (List.nodup_range.filter _).map_on fun w₁ hw₁ w₂ hw₂ heq => ?_, ?_⟩
            · exact blockNeClause_inj _ (List.mem_range.mp (List.mem_filter.mp hw₁).1)
                (List.mem_range.mp (List.mem_filter.mp hw₂).1) ((List.append_right_inj _).mp heq)
            · refine (List.nodup_finRange n).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_
              intro c' hc1 hc2
              rcases List.mem_map.mp hc1 with ⟨w₁, _, rfl⟩
              rcases List.mem_map.mp hc2 with ⟨w₂, _, heq⟩
              have hpre_eq := (List.append_inj heq.symm (by simp [length_blockNeClause])).1
              have h3 := (List.append_right_inj _).mp hpre_eq
              have hlt1 : k₁.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
              have hlt2 : k₂.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
              exact hne (Fin.ext (by have := blockNeClause_inj _ hlt1 hlt2 h3; omega))
          · intro c' hc1 c'' hc2 heq; subst heq
            rcases List.mem_map.mp hc1 with ⟨w₁, _, rfl⟩
            rcases List.mem_flatMap.mp hc2 with ⟨k, _, hc2'⟩
            rcases List.mem_map.mp hc2' with ⟨w₂, _, heq⟩
            have hlen := congrArg List.length heq
            simp only [List.length_append, length_blockNeClause] at hlen; omega
        · refine hjs_nd.pairwise_of_forall_ne fun j₁ _ j₂ _ hne => ?_
          intro c' hc1 hc2
          have hblk2 : ∀ (j : Fin n) (c'' : Clause (GridVar n)),
              c'' ∈ ((soplOutVals n).map fun w =>
                blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                blockNeClause (gridSuccVar (i1, a)) w) ++
              ((List.finRange n).flatMap fun k =>
                ((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
                  blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                  blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                  blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                  blockNeClause (gridPredVar (i2, k)) w) →
              (c''.drop (ptrBits n)).take (ptrBits n) =
                blockNeClause (gridPredVar (i1, a)) (j.val + 1) := by
            intro j c'' hc''
            simp only [List.mem_append, List.mem_map, List.mem_flatMap,
              List.mem_finRange, true_and] at hc''
            rcases hc'' with ⟨w, _, rfl⟩ | ⟨k, w, _, rfl⟩
            · rw [List.append_assoc, List.drop_left' (length_blockNeClause _ _),
                List.take_left' (length_blockNeClause _ _)]
            · rw [List.append_assoc, List.append_assoc,
                List.drop_left' (length_blockNeClause _ _),
                List.take_left' (length_blockNeClause _ _)]
          have heq2 := (hblk2 j₁ c' hc1).symm.trans (hblk2 j₂ c' hc2)
          have hlt1 : j₁.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
          have hlt2 : j₂.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
          exact hne (Fin.ext (by have := blockNeClause_inj _ hlt1 hlt2 heq2; omega))
      have hLmid_sub : ∀ c' ∈ Lmid, c' ∈ soplCNF n := fun c' hc' => by
        rcases List.mem_flatMap.mp hc' with ⟨j, _, hj⟩
        simp only [soplCNF_eq_append]
        simp only [List.mem_append]
        refine Or.inl (Or.inr ?_)
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨i, ?_⟩
        have hi2' : i.val + 2 < n := hi2
        simp only [hi2', ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨j, a, hj⟩
      obtain ⟨Smid, hSmid⟩ := exists_finset_sum_soplCNF R n Lmid hLmid_nd hLmid_sub
      refine ⟨Smid, fun x => ?_⟩
      rw [← hSmid x]
      dsimp only [Lmid]
      rw [List.map_flatMap, list_sum_flatMap_ring]
      have hper_j : ∀ j : Fin n,
          ((((soplOutVals n).map fun w =>
              blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
              blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
              blockNeClause (gridSuccVar (i1, a)) w) ++
            ((List.finRange n).flatMap fun k =>
              ((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
                blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                blockNeClause (gridPredVar (i2, k)) w)).map fun c' =>
            MvPolynomial.eval (bitPoint x) (c'.toBoolPoly R)).sum =
          (if gridSucc x (i, j) = some a ∧ gridPred x (i1, a) = some j then 1 else 0) *
            (if gridActive x (i1, a) then 0 else 1) := by
        intro j
        set edge : R := MvPolynomial.eval (bitPoint x)
          ((blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (i1, a)) (j.val + 1)).toBoolPoly R)
        have hedge_eq : edge =
            if gridSucc x (i, j) = some a ∧ gridPred x (i1, a) = some j then 1 else 0 := by
          dsimp only [edge]
          rw [Clause.toBoolPoly_append, map_mul,
            show MvPolynomial.eval (bitPoint x) ((blockNeClause (gridSuccVar (i, j))
              (a.val + 1)).toBoolPoly R) = if gridSucc x (i, j) = some a then 1 else 0 from
                eval_blockEqPoly_gridSucc (i, j) a x,
            show MvPolynomial.eval (bitPoint x) ((blockNeClause (gridPredVar (i1, a))
              (j.val + 1)).toBoolPoly R) = if gridPred x (i1, a) = some j then 1 else 0 from
                eval_blockEqPoly_gridPred (i1, a) j x]
          by_cases h1 : gridSucc x (i, j) = some a <;>
            by_cases h2 : gridPred x (i1, a) = some j <;> simp [h1, h2]
        rw [List.map_append, List.sum_append, List.map_map, List.map_flatMap,
          list_sum_flatMap_ring]
        have hfac1 : ∀ ws : List ℕ,
            (ws.map (fun w => MvPolynomial.eval (bitPoint x)
              (((blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (i1, a)) (j.val + 1)) ++
                blockNeClause (gridSuccVar (i1, a)) w).toBoolPoly R))).sum =
            edge * (ws.map fun w => MvPolynomial.eval (bitPoint x)
              ((blockNeClause (gridSuccVar (i1, a)) w).toBoolPoly R)).sum := by
          intro ws; induction ws with
          | nil => simp
          | cons w tl ih =>
            simp only [List.map_cons, List.sum_cons, ih, mul_add]
            congr 1; rw [Clause.toBoolPoly_append, map_mul]
        have hfac2 : ∀ k : Fin n,
            ((((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
              blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
              blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
              blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
              blockNeClause (gridPredVar (i2, k)) w).map fun c' =>
              MvPolynomial.eval (bitPoint x) (c'.toBoolPoly R)).sum =
            edge * (((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun w =>
              MvPolynomial.eval (bitPoint x)
                ((blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                  blockNeClause (gridPredVar (i2, k)) w).toBoolPoly R)).sum := by
          intro k
          rw [List.map_map]
          have hgen : ∀ ws : List ℕ,
              (ws.map fun w => MvPolynomial.eval (bitPoint x)
                ((blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                  blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                  blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                  blockNeClause (gridPredVar (i2, k)) w).toBoolPoly R)).sum =
              edge * (ws.map fun w => MvPolynomial.eval (bitPoint x)
                ((blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                  blockNeClause (gridPredVar (i2, k)) w).toBoolPoly R)).sum := by
            intro ws; induction ws with
            | nil => simp
            | cons w tl ih =>
              simp only [List.map_cons, List.sum_cons, ih, mul_add]
              congr 1
              rw [List.append_assoc (blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (i1, a)) (j.val + 1)),
                Clause.toBoolPoly_append, map_mul]
          exact hgen _
        rw [show (((soplOutVals n).map ((fun c' => MvPolynomial.eval (bitPoint x)
            (c'.toBoolPoly R)) ∘ fun w => blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
            blockNeClause (gridSuccVar (i1, a)) w)).sum) = _ from hfac1 (soplOutVals n)]
        simp_rw [hfac2]
        have hsc : ∀ ks : List (Fin n),
            (ks.map fun k => edge * (((List.range (2 ^ ptrBits n)).filter
              (· ≠ a.val + 1)).map fun w => MvPolynomial.eval (bitPoint x)
              ((blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                blockNeClause (gridPredVar (i2, k)) w).toBoolPoly R)).sum).sum =
            edge * (ks.map fun k => (((List.range (2 ^ ptrBits n)).filter
              (· ≠ a.val + 1)).map fun w => MvPolynomial.eval (bitPoint x)
              ((blockNeClause (gridSuccVar (i1, a)) (k.val + 1) ++
                blockNeClause (gridPredVar (i2, k)) w).toBoolPoly R)).sum).sum := by
          intro ks; induction ks with
          | nil => simp
          | cons k tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        rw [hsc, ← mul_add, ← list_sum_flatMap_ring, hedge_eq]
        congr 1
        exact notAct_sum_eq R n i1 a hi2 x
      simp_rw [hper_j]
      have hsum_js :
          (js.map fun j =>
            (if gridSucc x (i, j) = some a ∧
              gridPred x (i1, a) = some j then (1 : R) else 0) *
              (if gridActive x (i1, a) then 0 else 1)).sum =
          if (∃ j : Fin n, gridSucc x (i, j) = some a ∧ gridPred x (i1, a) = some j ∧
              j.val.testBit (soplDagBits n - 1) = (p0.val != 0)) ∧ ¬ gridActive x (i1, a)
          then 1 else 0 := by
        have hjs_nd : js.Nodup := (List.nodup_finRange n).filter _
        rw [← List.sum_toFinset _ hjs_nd]
        cases hgp : gridPred x (i1, a) with
        | none => simp
        | some j0 =>
          by_cases hcond : gridSucc x (i, j0) = some a ∧
              j0.val.testBit (soplDagBits n - 1) = (p0.val != 0) ∧ ¬ gridActive x (i1, a)
          · have hj0_mem : j0 ∈ js.toFinset := by simp [js, hcond.2.1]
            rw [Finset.sum_eq_single j0]
            · simp [hcond.1, hcond.2.1, hcond.2.2]
            · intro j' _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd hj0_mem hnot
          · have hnot_ex : ¬ ((∃ j : Fin n, gridSucc x (i, j) = some a ∧ some j0 = some j ∧
                j.val.testBit (soplDagBits n - 1) = (p0.val != 0)) ∧ ¬ gridActive x (i1, a)) := by
              rintro ⟨⟨j, h1, h2, h3⟩, h4⟩
              injection h2 with hj; subst hj
              exact hcond ⟨h1, h3, h4⟩
            simp only [hnot_ex, ↓reduceIte]
            refine Finset.sum_eq_zero fun j' hj' => ?_
            by_cases hEq : j0 = j'
            · subst hEq
              have hbit' : j0.val.testBit (soplDagBits n - 1) = (p0.val != 0) := by
                simpa [js] using List.mem_toFinset.mp hj'
              by_cases hs' : gridSucc x (i, j0) = some a
              · have ha' : gridActive x (i1, a) := by
                  by_contra hna; exact hcond ⟨hs', hbit', hna⟩
                simp [hs', ha']
              · simp [hs']
            · simp [hEq]
      rw [hsum_js]
      refine eval_toBoolPoly_eq_ite _ _ ?_
      rw [clause_append_eval_false, noSink_macro_pre n r hr1 hi1 c0 c1 d0 p0 hptg0 hmod0 x,
        eval_bn_succ_false n _ (by decide)]
      have hzero := embed_rawSucc_zero_iff n x r1 c1 hmod0 hm1
      have hi1_eq : (⟨r1.val / (2 * soplDagBits n), by dsimp only [r1]; omega⟩ : Fin n) = i1 :=
        Fin.ext hdiv1
      dsimp only at hzero
      rw [hi1_eq] at hzero
      rw [hzero]
      constructor
      · rintro ⟨⟨_, j, h1, h2, h3, _, _⟩, hna⟩; exact ⟨⟨j, h1, h2, h3⟩, hna⟩
      · rintro ⟨⟨j, h1, h2, h3⟩, hna⟩
        exact ⟨⟨hm1, j, h1, h2, h3, hd0_0,
          noSink_ptg0_c0 n r hr1 c0 c1 p0 hptg0 hmod0 hm1 j h3⟩, hna⟩
    · refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
      rw [clause_append_eval_false, eval_bn_succ_false n _ hv_lt] at hf
      by_cases hv0 : v = 0
      · subst hv0
        by_cases hmod0 : r1.val % (2 * soplDagBits n) = 0
        · rcases (noSink_macro_pre n r hr1 hi1 c0 c1 d0 p0 hptg0 hmod0 x).mp hf.1 with
            ⟨hm1, _, _, _, _, hd0_0, _⟩
          exact hcase ⟨hmod0, hm1, rfl, hd0_0⟩
        · exact noSink_mid_nonzero n r hr1 c0 c1 d0 p0 x hmod0 hf.1 hf.2
      · have hle := embedSoPLSuccRaw_le_two n x (r1, c1)
        have hfv : embedSoPLSuccRaw n x (r1, c1) = v := hf.2
        have hv12 : 0 < v ∧ v ≤ 2 := by omega
        have hsd : sparseSoPLSuccDir (embedSoPLToSparse n x) (r1, c1) =
            some ⟨v - 1, by omega⟩ := by
          simp only [sparseSoPLSuccDir_eq_decodeOpt]
          rw [decodeOpt_eq_some_iff, decodeNat_embedSucc]
          dsimp only; omega
        obtain ⟨c2, htg1, _⟩ := (embed_edge_matching n x r1 hr2 c1).1 ⟨v - 1, by omega⟩ hsd
        have hbad := (List.mem_filter.mp hv_bad).2
        simp only [hv12, and_self, ↓reduceDIte] at hbad
        change (dagSuccTarget n (r1, c1) ⟨v - 1, _⟩).isNone = true at hbad
        rw [htg1] at hbad
        exact Bool.false_ne_true hbad
  · cases htg1 : dagSuccTarget n (r1, c1) d1 with
    | none =>
      change dagSuccTarget n (⟨r.val + 1, hr1⟩, c1) d1 = none at htg1
      rw [htg1] at hd1; simp at hd1
    | some c2 =>
      rw [htg1] at hd1
      simp only [List.mem_map] at hd1
      rcases hd1 with ⟨w, hw_bad, rfl⟩
      have hw_lt : w < 4 := List.mem_range.mp (List.mem_filter.mp hw_bad).1
      refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
      rw [clause_append_eval_false, clause_append_eval_false,
        eval_bn_succ_false n _ (by omega), eval_bn_pred_false n _ hw_lt] at hf
      have hsd : sparseSoPLSuccDir (embedSoPLToSparse n x) (r1, c1) = some d1 := by
        simp only [sparseSoPLSuccDir_eq_decodeOpt]; rw [decodeOpt_eq_some_iff,
          decodeNat_embedSucc]; exact hf.1.2
      obtain ⟨c2', htg1', hpred1'⟩ := (embed_edge_matching n x r1 hr2 c1).1 d1 hsd
      rw [htg1] at htg1'; injection htg1' with hc_eq; subst hc_eq
      simp only [sparseSoPLPred_eq_bind] at hpred1'
      cases hpd : sparseSoPLPredDir (embedSoPLToSparse n x) (⟨r.val + 2, hr2⟩, c2) with
      | none => rw [hpd] at hpred1'; simp at hpred1'
      | some p1 =>
        rw [hpd, Option.bind_some] at hpred1'
        have hraw_p : embedSoPLPredRaw n x (⟨r.val + 2, hr2⟩, c2) = p1.val + 1 := by
          simp only [sparseSoPLPredDir_eq_decodeOpt] at hpd
          rwa [decodeOpt_eq_some_iff, decodeNat_embedPred] at hpd
        have hw_eq : w = p1.val + 1 := hf.2.symm.trans hraw_p
        have hw12 : 0 < w ∧ w ≤ 2 := by omega
        have hbad := (List.mem_filter.mp hw_bad).2
        simp only [hw12, and_self, ↓reduceDIte, decide_eq_true_eq] at hbad
        have hp_eq : (⟨w - 1, by omega⟩ : Fin 2) = p1 := Fin.ext (by dsimp only; omega)
        rw [hp_eq] at hbad
        exact hbad hpred1'

/-! ## Case 3b: `noSinkClauses` when `¬ r.val + 2 < dagRows n` (`r1 = lastR`) -/

private theorem decomp_noSink_last (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (r : Fin (dagRows n)) (hr1 : r.val + 1 < dagRows n) (hr2 : ¬ r.val + 2 < dagRows n)
    (c0 c1 : Fin (dagCols n)) (d0 p0 : Fin 2)
    (hptg0 : dagPredTarget n (⟨r.val + 1, hr1⟩, c1) p0 = some c0)
    {c : Clause (SparseSoPLVar n)}
    (hc :
      let r1 : Fin (dagRows n) := ⟨r.val + 1, hr1⟩
      let pre := blockNeClause (sparseSoPLSuccVar (r, c0)) (d0.val + 1) ++
        blockNeClause (sparseSoPLPredVar (r1, c1)) (p0.val + 1)
      c ∈ ([0, 3].map fun v => pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) v)) :
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) (c.toBoolPoly R) =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hb_pos : 0 < soplDagBits n := by simp only [soplDagBits_eq_max]; omega
  have hb2 : 0 < 2 * soplDagBits n := by omega
  let r1 : Fin (dagRows n) := ⟨r.val + 1, hr1⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let pre := blockNeClause (sparseSoPLSuccVar (r, c0)) (d0.val + 1) ++
    blockNeClause (sparseSoPLPredVar (r1, c1)) (p0.val + 1)
  have hi1 : r.val / (2 * soplDagBits n) + 1 < n := by
    have h1 : r.val < (n - 1) * (2 * soplDagBits n) := by
      simp only [dagRows_eq_mul_add] at hr1; omega
    have h2 : r.val / (2 * soplDagBits n) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  dsimp only at hc
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨v, rfl | rfl, rfl⟩
  · have hr1_last : r1.val = (n - 1) * (2 * soplDagBits n) := by
      have hlt := r1.isLt; dsimp only [r1] at hlt ⊢; simp only [dagRows_eq_mul_add] at hr1 hr2 hlt;
        omega
    have hmod0 : r1.val % (2 * soplDagBits n) = 0 := by rw [hr1_last, Nat.mul_mod_left]
    have hn2 : 1 < n := by
      have hpos : 0 < (n - 1) * (2 * soplDagBits n) := by dsimp only [r1] at hr1_last; omega
      by_contra hle; have : n - 1 = 0 := by omega
      rw [this, zero_mul] at hpos; omega
    by_cases hcase : dagColM c1 = 0 ∧ d0.val = 0
    · rcases hcase with ⟨hm1, hd0_0⟩
      have hdiv_r : r.val / (2 * soplDagBits n) = n - 2 := by
        have hr_eq : r.val = (n - 2) * (2 * soplDagBits n) + (2 * soplDagBits n - 1) := by
          have hr1_eq : r1.val = r.val + 1 := rfl
          have : (n - 1) * (2 * soplDagBits n) =
              (n - 2) * (2 * soplDagBits n) + 2 * soplDagBits n := by
            cases n with
            | zero => omega
            | succ m => cases m with | zero => omega | succ k => simp; ring
          omega
        rw [hr_eq, mul_comm (n - 2), Nat.mul_add_div hb2, Nat.div_eq_of_lt (by omega), add_zero]
      let prev : Fin n := ⟨n - 2, by omega⟩
      let a := dagColA c1
      let js : List (Fin n) := (List.finRange n).filter fun j =>
        j.val.testBit (soplDagBits n - 1) == (p0.val != 0)
      let Llast : List (Clause (GridVar n)) :=
        js.flatMap fun j =>
          (soplOutVals n).map fun w =>
            blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (last, a)) (j.val + 1) ++
            blockNeClause (gridSuccVar (last, a)) w
      have hLlast_nd : Llast.Nodup := by
        have hjs_nd : js.Nodup := (List.nodup_finRange n).filter _
        rw [List.nodup_flatMap]
        refine ⟨fun j _ => (soplOutVals_nodup n).map_on fun w₁ hw₁ w₂ hw₂ heq => ?_, ?_⟩
        · exact blockNeClause_inj _ (soplOutVals_lt hw₁) (soplOutVals_lt hw₂)
            ((List.append_right_inj _).mp heq)
        · refine hjs_nd.pairwise_of_forall_ne fun j₁ _ j₂ _ hne => ?_
          intro c' hc1 hc2
          rcases List.mem_map.mp hc1 with ⟨w₁, _, rfl⟩
          rcases List.mem_map.mp hc2 with ⟨w₂, _, heq⟩
          have h2eq := (List.append_inj heq.symm (by simp [length_blockNeClause])).1
          have hblk2 := (List.append_inj h2eq (by simp [length_blockNeClause])).2
          have hlt1 : j₁.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
          have hlt2 : j₂.val + 1 < 2 ^ ptrBits n := by have := lt_two_pow_ptrBits n; omega
          exact hne (Fin.ext (by have := blockNeClause_inj _ hlt1 hlt2 hblk2; omega))
      have hLlast_sub : ∀ c' ∈ Llast, c' ∈ soplCNF n := fun c' hc' => by
        rcases List.mem_flatMap.mp hc' with ⟨j, _, hj⟩
        simp only [soplCNF_eq_append]
        simp only [List.mem_append]
        refine Or.inr ?_
        simp only [hn2, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨j, a, hj⟩
      obtain ⟨Slast, hSlast⟩ := exists_finset_sum_soplCNF R n Llast hLlast_nd hLlast_sub
      refine ⟨Slast, fun x => ?_⟩
      rw [← hSlast x]
      dsimp only [Llast]
      rw [List.map_flatMap, list_sum_flatMap_ring]
      have hper_j : ∀ j : Fin n,
          (((soplOutVals n).map fun w =>
            blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (last, a)) (j.val + 1) ++
            blockNeClause (gridSuccVar (last, a)) w).map fun c' =>
            MvPolynomial.eval (bitPoint x) (c'.toBoolPoly R)).sum =
          (if gridSucc x (prev, j) = some a ∧ gridPred x (last, a) = some j then 1 else 0) *
            (if (gridSucc x (last, a)).isSome then 0 else 1) := by
        intro j
        rw [List.map_map]
        have hfac : ∀ ws : List ℕ,
            (ws.map fun w => MvPolynomial.eval (bitPoint x)
              (((blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (last, a)) (j.val + 1)) ++
                blockNeClause (gridSuccVar (last, a)) w).toBoolPoly R)).sum =
            MvPolynomial.eval (bitPoint x)
              ((blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (last, a)) (j.val + 1)).toBoolPoly R) *
            (ws.map fun w => MvPolynomial.eval (bitPoint x)
              ((blockNeClause (gridSuccVar (last, a)) w).toBoolPoly R)).sum := by
          intro ws; induction ws with
          | nil => simp
          | cons w tl ih =>
            simp only [List.map_cons, List.sum_cons, ih, mul_add]
            congr 1; rw [Clause.toBoolPoly_append, map_mul]
        change ((soplOutVals n).map fun w => MvPolynomial.eval (bitPoint x)
          (((blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (last, a)) (j.val + 1)) ++
            blockNeClause (gridSuccVar (last, a)) w).toBoolPoly R)).sum = _
        rw [hfac, outVals_sum_eq, Clause.toBoolPoly_append, map_mul,
          show MvPolynomial.eval (bitPoint x) ((blockNeClause (gridSuccVar (prev, j))
            (a.val + 1)).toBoolPoly R) = if gridSucc x (prev, j) = some a then 1 else 0 from
              eval_blockEqPoly_gridSucc (prev, j) a x,
          show MvPolynomial.eval (bitPoint x) ((blockNeClause (gridPredVar (last, a))
            (j.val + 1)).toBoolPoly R) = if gridPred x (last, a) = some j then 1 else 0 from
              eval_blockEqPoly_gridPred (last, a) j x]
        by_cases h1 : gridSucc x (prev, j) = some a <;>
          by_cases h2 : gridPred x (last, a) = some j <;> simp [h1, h2]
      simp_rw [hper_j]
      have hsum_js :
          (js.map fun j =>
            (if gridSucc x (prev, j) = some a ∧
              gridPred x (last, a) = some j then (1 : R) else 0) *
              (if (gridSucc x (last, a)).isSome then 0 else 1)).sum =
          if (∃ j : Fin n, gridSucc x (prev, j) = some a ∧ gridPred x (last, a) = some j ∧
              j.val.testBit (soplDagBits n - 1) = (p0.val != 0)) ∧
            ¬ (gridSucc x (last, a)).isSome
          then 1 else 0 := by
        have hjs_nd : js.Nodup := (List.nodup_finRange n).filter _
        rw [← List.sum_toFinset _ hjs_nd]
        cases hgp : gridPred x (last, a) with
        | none => simp
        | some j0 =>
          by_cases hcond : gridSucc x (prev, j0) = some a ∧
              j0.val.testBit (soplDagBits n - 1) = (p0.val != 0) ∧
              ¬ (gridSucc x (last, a)).isSome
          · have hj0_mem : j0 ∈ js.toFinset := by simp [js, hcond.2.1]
            rw [Finset.sum_eq_single j0]
            · simp [hcond.1, hcond.2.1, hcond.2.2]
            · intro j' _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd hj0_mem hnot
          · have hnot_ex : ¬ ((∃ j : Fin n, gridSucc x (prev, j) = some a ∧
                some j0 = some j ∧ j.val.testBit (soplDagBits n - 1) = (p0.val != 0)) ∧
                ¬ (gridSucc x (last, a)).isSome) := by
              rintro ⟨⟨j, h1, h2, h3⟩, h4⟩
              injection h2 with hj; subst hj
              exact hcond ⟨h1, h3, h4⟩
            simp only [hnot_ex, ↓reduceIte]
            refine Finset.sum_eq_zero fun j' hj' => ?_
            by_cases hEq : j0 = j'
            · subst hEq
              have hbit' : j0.val.testBit (soplDagBits n - 1) = (p0.val != 0) := by
                simpa [js] using List.mem_toFinset.mp hj'
              by_cases hs' : gridSucc x (prev, j0) = some a
              · have ha' : (gridSucc x (last, a)).isSome := by
                  by_contra hna; exact hcond ⟨hs', hbit', hna⟩
                simp [hs', ha']
              · simp [hs']
            · simp [hEq]
      rw [hsum_js]
      refine eval_toBoolPoly_eq_ite _ _ ?_
      rw [clause_append_eval_false, noSink_macro_pre n r hr1 hi1 c0 c1 d0 p0 hptg0 hmod0 x,
        eval_bn_succ_false n _ (by decide)]
      have hzero := embed_rawSucc_zero_iff n x r1 c1 hmod0 hm1
      have hdiv1 : r1.val / (2 * soplDagBits n) = n - 1 := by
        rw [hr1_last, Nat.mul_div_cancel _ hb2]
      have hprev_eq : (⟨r.val / (2 * soplDagBits n), by omega⟩ : Fin n) = prev := Fin.ext hdiv_r
      have hlast_eq : (⟨r.val / (2 * soplDagBits n) + 1, hi1⟩ : Fin n) = last :=
        Fin.ext (by dsimp [last]; omega)
      have hlast1_eq : (⟨r1.val / (2 * soplDagBits n), by omega⟩ : Fin n) = last :=
        Fin.ext hdiv1
      dsimp only at hzero
      rw [hlast1_eq] at hzero
      have hact_last : gridActive x (last, a) ↔ (gridSucc x (last, a)).isSome := by
        simp only [gridActive_iff]
        have hnl : ¬ last.val + 1 < n := by dsimp [last]; omega
        simp [hnl]
      rw [hprev_eq, hlast_eq, hzero, hact_last]
      constructor
      · rintro ⟨⟨_, j, h1, h2, h3, _, _⟩, hna⟩; exact ⟨⟨j, h1, h2, h3⟩, hna⟩
      · rintro ⟨⟨j, h1, h2, h3⟩, hna⟩
        exact ⟨⟨hm1, j, h1, h2, h3, hd0_0,
          noSink_ptg0_c0 n r hr1 c0 c1 p0 hptg0 hmod0 hm1 j h3⟩, hna⟩
    · refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
      rw [clause_append_eval_false] at hf
      rcases (noSink_macro_pre n r hr1 hi1 c0 c1 d0 p0 hptg0 hmod0 x).mp hf.1 with
        ⟨hm1, _, _, _, _, hd0_0, _⟩
      exact hcase ⟨hm1, hd0_0⟩
  · refine sat_empty_decomp R n _ fun x => Bool.eq_true_of_not_eq_false fun hf => ?_
    rw [clause_append_eval_false, eval_bn_succ_false n _ (by decide)] at hf
    have hle := embedSoPLSuccRaw_le_two n x (⟨r.val + 1, hr1⟩, c1)
    have hf2 := hf.2
    omega

/-! ## Main theorem: `sparseSoPLCNF_clause_decomp` -/

/-- Every clause of `sparseSoPLCNF n` pulls back along `embedSoPLToSparse n` to an exact sum of
`soplCNF n` clauses over any commutative ring `R`. -/
public theorem sparseSoPLCNF_clause_decomp (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    {c : Clause (SparseSoPLVar n)} (hc : c ∈ sparseSoPLCNF n) :
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) (c.toBoolPoly R) =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) := by
  simp only [sparseSoPLCNF_eq_append] at hc
  simp only [List.mem_append] at hc
  rcases hc with (h1 | h2) | h3
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨col, d, rfl⟩
    exact decomp_sink R n col d
  · exact decomp_src R n h2
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h3
    rcases h3 with ⟨r, hr_mem⟩
    by_cases hr1 : r.val + 1 < dagRows n
    · rw [dite_eq_left hr1] at hr_mem
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hr_mem
      rcases hr_mem with ⟨c0, d0, hd0⟩
      cases htg0 : dagSuccTarget n (r, c0) d0 with
      | none => rw [htg0] at hd0; simp at hd0
      | some c1 =>
        rw [htg0] at hd0
        simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hd0
        rcases hd0 with ⟨p0, hptg0, hp0⟩
        by_cases hr2 : r.val + 2 < dagRows n
        · rw [dite_eq_left hr2] at hp0
          exact decomp_noSink_mid R n r hr1 hr2 c0 c1 d0 p0 hptg0 hp0
        · rw [dite_eq_right hr2] at hp0
          exact decomp_noSink_last R n r hr1 hr2 c0 c1 d0 p0 hptg0 hp0
    · rw [dite_eq_right hr1] at hr_mem
      simp at hr_mem

end

end Papers.arxiv_2205_02168
