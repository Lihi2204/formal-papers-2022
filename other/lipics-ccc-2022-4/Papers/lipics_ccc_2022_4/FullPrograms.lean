module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors",
   lipics-ccc-2022-4, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_4.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Full Read-Once Linear Branching Programs (Section 5, Lemma 16)

This module formalizes Lemma 16 of Gryaznov, Pudlák, and Talebanfard:

- `lemma_16_weaklyReadOnce` (and `lemma_16_weaklyReadOnce_of_pos`): every weakly read-once
  linear branching program `P` of size `s` can be transformed into an equivalent full weakly
  read-once linear branching program `P'` of size at most `s + 2 * n * s` (`≤ 3 * n * s` for
  `1 ≤ n`) in which every antichain has size at most `2 * s`.
- `lemma_16_stronglyReadOnce_effective` (and `lemma_16_stronglyReadOnce_effective_of_pos`): when
  `P` is strongly read-once, eliminating trivial zero queries and applying the multipath
  construction yields an equivalent full, weakly read-once, effectively strongly read-once
  program (`IsEffectivelyStronglyReadOnce`) with the same size and antichain bounds.
- `counterexample_lemma16_multipath_stronglyReadOnce`: an explicit 9-node strongly read-once
  `BoolLinearBP 5` showing that inserting any multipath node completing `Pre(v)` along an edge
  `u → v` fails literal `IsStronglyReadOnce`, justifying `IsEffectivelyStronglyReadOnce`.
-/

public section

namespace Papers.lipics_ccc_2022_4

open LinearBP

/-! ### General Path and Subspace Helpers -/

section Helpers

private theorem pathFrom_rank_le {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u v : Fin P.size} (p : P.PathFrom u v) : P.rank v ≤ P.rank u := by
  induction p with
  | nil _ => exact le_rfl
  | @step u w v q c0 c1 b hs hw rest ih =>
    subst hw
    split_ifs at ih with hb
    · exact ih.trans (P.rank_lt_zero u q c0 c1 hs).le
    · exact ih.trans (P.rank_lt_one u q c0 c1 hs).le

private theorem pathFrom_self_queries_nil {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {v : Fin P.size} (p : P.PathFrom v v) : p.queries = [] := by
  cases p with
  | nil _ => rfl
  | @step _ w _ q c0 c1 b hs hw rest =>
    have hle := pathFrom_rank_le rest
    have hlt : P.rank w < P.rank v := by
      subst hw; split_ifs
      · exact P.rank_lt_zero v q c0 c1 hs
      · exact P.rank_lt_one v q c0 c1 hs
    omega

private theorem pre_source_eq_bot {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    P.Pre P.source = ⊥ := by
  rw [Pre, Submodule.span_eq_bot]
  rintro q ⟨p, hq⟩
  rw [pathFrom_self_queries_nil p] at hq
  simp at hq

private theorem pathFrom_eq_nil_or_append_single {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u w : Fin P.size} (p : P.PathFrom u w) :
    (u = w ∧ p.queries = []) ∨
    ∃ (m : Fin P.size) (q : LinearForm n) (c0 c1 : Fin P.size) (b : ZMod 2)
      (pm : P.PathFrom u m),
      pm.length < p.length ∧ P.step m = .query q c0 c1 ∧
      w = (if b = 0 then c0 else c1) ∧ p.queries = pm.queries ++ [q] := by
  induction p with
  | nil _ => exact Or.inl ⟨rfl, rfl⟩
  | @step u' w' v' q' c0' c1' b' hs' hw' rest ih =>
    rcases ih with ⟨rfl, hnil⟩ | ⟨m, q, c0, c1, b, pm, hlen, hsm, hwm, hqm⟩
    · exact Or.inr ⟨u', q', c0', c1', b', .nil u', by simp [PathFrom.length], hs', hw',
        by simp [PathFrom.queries, hnil]⟩
    · refine Or.inr ⟨m, q, c0, c1, b, .step q' c0' c1' b' hs' hw' pm, ?_, hsm, hwm, ?_⟩
      · simp only [PathFrom.length] at hlen ⊢; omega
      · simp [PathFrom.queries, hqm]

private theorem pre_edge_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u c0 c1 : Fin P.size} {q : LinearForm n} (hu : P.IsReachable u)
    (hs : P.step u = .query q c0 c1) (b : Bool) :
    P.Pre u ⊔ Submodule.span (ZMod 2) {q} ≤ P.Pre (if b then c1 else c0) := by
  let bz : ZMod 2 := if b then 1 else 0
  have htarget : (if b then c1 else c0) = (if bz = 0 then c0 else c1) := by
    cases b <;> simp [bz]
  refine sup_le ?_ ?_
  · rw [Pre, Submodule.span_le]
    rintro q' ⟨pu, hq'⟩
    exact Submodule.subset_span ⟨pu.append (.step q c0 c1 bz hs htarget (.nil _)), by simp [hq']⟩
  · rw [Submodule.span_le]
    rintro q' hq'
    rw [Set.mem_singleton_iff] at hq'
    rw [hq']
    rcases hu with ⟨pu⟩
    exact Submodule.subset_span ⟨pu.append (.step q c0 c1 bz hs htarget (.nil _)),
      by simp [PathFrom.queries]⟩

private theorem finrank_linearForm (n : ℕ) : Module.finrank (ZMod 2) (LinearForm n) = n := by
  have hcard : Module.finrank (ZMod 2) (LinearForm n) = Fintype.card (Fin n) :=
    Module.finrank_eq_card_basis ((Pi.basisFun (ZMod 2) (Fin n)).dualBasis)
  simp [hcard]

private theorem zmod2_eq_one_of_ne_zero : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

private theorem exists_compl_basis_aux {n : ℕ} (T : Submodule (ZMod 2) (LinearForm n)) :
    ∀ k (S : Submodule (ZMod 2) (LinearForm n)),
      S ≤ T → Module.finrank (ZMod 2) T - Module.finrank (ZMod 2) S = k →
      ∃ v : Fin k → LinearForm n, LinearIndependent (ZMod 2) v ∧
        S ⊔ Submodule.span (ZMod 2) (Set.range v) = T ∧
        Disjoint S (Submodule.span (ZMod 2) (Set.range v)) := by
  intro k; induction k with
  | zero =>
    intro S hST hk
    have hle := Submodule.finrank_mono (R := ZMod 2) hST
    refine ⟨Fin.elim0, linearIndependent_empty_type, ?_, ?_⟩
    · simp [Set.range_eq_empty, Submodule.eq_of_le_of_finrank_eq hST (by omega)]
    · simp [Set.range_eq_empty]
  | succ k ih =>
    intro S hST hk
    obtain ⟨q, hqT, hqS⟩ : ∃ q ∈ T, q ∉ S := by
      by_contra hall; push Not at hall
      have heq := le_antisymm hST fun q hq => hall q hq; subst heq; omega
    have hq0 : q ≠ 0 := fun h => hqS (h ▸ S.zero_mem)
    let Q := Submodule.span (ZMod 2) {q}
    have hdisjSQ : Disjoint S Q := by
      rw [Submodule.disjoint_def]; intro x hxS hxQ
      rcases Submodule.mem_span_singleton.mp hxQ with ⟨a, rfl⟩
      rcases eq_or_ne a 0 with rfl | ha; · simp
      · rw [zmod2_eq_one_of_ne_zero a ha, one_smul] at hxS; exact absurd hxS hqS
    let S' := S ⊔ Q
    have hS'T : S' ≤ T := sup_le hST (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqT))
    have hfinS' : Module.finrank (ZMod 2) S' = Module.finrank (ZMod 2) S + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S Q
      have h2 : Module.finrank (ZMod 2) Q = 1 := finrank_span_singleton hq0
      have h3 : Module.finrank (ZMod 2) ↥(S ⊓ Q) = 0 := by rw [disjoint_iff.mp hdisjSQ, finrank_bot]
      change Module.finrank (ZMod 2) ↥(S ⊔ Q) = _; omega
    have hleT := Submodule.finrank_mono (R := ZMod 2) hS'T
    obtain ⟨v', hli', hsup', hdisj'⟩ := ih S' hS'T (by omega)
    have hrng : Set.range (Fin.cons q v') = insert q (Set.range v') := by ext z; simp [eq_comm]
    refine ⟨Fin.cons q v', ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc i
      rw [Fin.sum_univ_succ] at hc; simp only [Fin.cons_zero, Fin.cons_succ] at hc
      have hw_zero := (Submodule.disjoint_def.mp hdisj') _
        (eq_neg_of_add_eq_zero_right hc ▸
          S'.neg_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl))))
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      have hc0 : c 0 = 0 := by
        rw [hw_zero, add_zero] at hc; by_contra hne
        rw [zmod2_eq_one_of_ne_zero (c 0) hne, one_smul] at hc; exact hq0 hc
      cases i using Fin.cases with
      | zero => exact hc0
      | succ j => exact (Fintype.linearIndependent_iff.mp hli') _ hw_zero j
    · rw [hrng, Submodule.span_insert, ← sup_assoc]; exact hsup'
    · rw [Submodule.disjoint_def]; intro x hxS hxsp
      rw [hrng, Submodule.span_insert] at hxsp
      rcases Submodule.mem_sup.mp hxsp with ⟨y, hyQ, w, hwv, rfl⟩
      have hw0 := (Submodule.disjoint_def.mp hdisj') _ (by
        simpa using S'.sub_mem (Submodule.mem_sup_left hxS) (Submodule.mem_sup_right hyQ)) hwv
      rw [hw0, add_zero] at hxS ⊢; exact (Submodule.disjoint_def.mp hdisjSQ) _ hxS hyQ

private noncomputable def complData {n : ℕ}
    (S T : Submodule (ZMod 2) (LinearForm n)) (hST : S ≤ T) :
    Σ len : ℕ, { v : Fin len → LinearForm n //
      len ≤ n ∧ LinearIndependent (ZMod 2) v ∧
      S ⊔ Submodule.span (ZMod 2) (Set.range v) = T ∧
      Disjoint S (Submodule.span (ZMod 2) (Set.range v)) } :=
  let k := Module.finrank (ZMod 2) T - Module.finrank (ZMod 2) S
  have hEx := exists_compl_basis_aux T k S hST rfl
  have hk : k ≤ n := by have hT := Submodule.finrank_le T; rw [finrank_linearForm] at hT; omega
  ⟨k, Classical.choose hEx, hk, Classical.choose_spec hEx⟩

private theorem notMem_sup_span_lt {n : ℕ} {S : Submodule (ZMod 2) (LinearForm n)}
    {len : ℕ} {v : Fin len → LinearForm n} (hli : LinearIndependent (ZMod 2) v)
    (hdisj : Disjoint S (Submodule.span (ZMod 2) (Set.range v))) (j : Fin len) :
    v j ∉ S ⊔ Submodule.span (ZMod 2) (v '' { i : Fin len | i.1 < j.1 }) := by
  intro hmem
  rcases Submodule.mem_sup.mp hmem with ⟨s, hs, w, hw, hsw⟩
  have hs_range : s ∈ Submodule.span (ZMod 2) (Set.range v) := by
    rw [(sub_eq_of_eq_add hsw.symm).symm]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.span_mono (Set.image_subset_range _ _) hw)
  have hs_zero : s = 0 := by
    have : s ∈ S ⊓ Submodule.span (ZMod 2) (Set.range v) := ⟨hs, hs_range⟩
    rw [hdisj.eq_bot] at this; exact this
  rw [hs_zero, zero_add] at hsw
  rw [hsw] at hw
  exact hli.notMem_span_image (by simp) hw

end Helpers

/-! ### Zero-Query Elimination for Strongly Read-Once Programs -/

section StripZero

private noncomputable def isZeroForm {n : ℕ} (q : LinearForm n) : Bool := by
  classical
  exact decide (q = 0)

private theorem isZeroForm_eq_true {n : ℕ} {q : LinearForm n} :
    isZeroForm q = true ↔ q = 0 := by
  classical
  simp [isZeroForm]

private noncomputable def resolveZero {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) : Fin P.size :=
  match h : P.step v with
  | .query q c0 _ =>
    if isZeroForm q then
      have : P.rank c0 < P.rank v := P.rank_lt_zero v q c0 _ h
      resolveZero P c0
    else v
  | .sink _ => v
termination_by P.rank v

private theorem resolveZero_rank_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) : P.rank (resolveZero P v) ≤ P.rank v := by
  have hrec : ∀ r (v : Fin P.size), P.rank v = r → P.rank (resolveZero P v) ≤ P.rank v := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr; subst hr; unfold resolveZero; split
      · rename_i q c0 c1 h; split_ifs
        · have hlt := P.rank_lt_zero v q c0 c1 h
          exact (ih (P.rank c0) hlt c0 rfl).trans hlt.le
        · exact le_rfl
      · exact le_rfl
  exact hrec (P.rank v) v rfl

private theorem resolveZero_evalAt {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) (x : Fin n → ZMod 2) : P.evalAt (resolveZero P v) x = P.evalAt v x := by
  have hrec : ∀ r (v : Fin P.size), P.rank v = r →
      P.evalAt (resolveZero P v) x = P.evalAt v x := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr; subst hr; unfold resolveZero; split
      · rename_i q c0 c1 h; split_ifs with hq
        · rw [isZeroForm_eq_true] at hq; subst hq; have hlt := P.rank_lt_zero v 0 c0 c1 h
          rw [ih (P.rank c0) hlt c0 rfl]; exact (evalAt_query_zero P h (by simp)).symm
        · rfl
      · rfl
  exact hrec (P.rank v) v rfl

private theorem resolveZero_reachable {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) : P.Reachable v (resolveZero P v) := by
  have hrec : ∀ r (v : Fin P.size), P.rank v = r → P.Reachable v (resolveZero P v) := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr; subst hr; unfold resolveZero; split
      · rename_i q c0 c1 h; split_ifs
        · have hlt := P.rank_lt_zero v q c0 c1 h
          exact Reachable.trans ⟨.step q c0 c1 0 h (by simp) (.nil _)⟩ (ih _ hlt c0 rfl)
        · exact Reachable.refl P v
      · exact Reachable.refl P v
  exact hrec (P.rank v) v rfl

private theorem resolveZero_ne_zero {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) {q : LinearForm n} {c0 c1 : Fin P.size}
    (hs : P.step (resolveZero P v) = .query q c0 c1) : q ≠ 0 := by
  have hrec : ∀ r (v : Fin P.size), P.rank v = r →
      ∀ {q c0 c1}, P.step (resolveZero P v) = .query q c0 c1 → q ≠ 0 := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr q c0 c1 hs'; subst hr; unfold resolveZero at hs'; split at hs'
      · rename_i q' a0 a1 h; split_ifs at hs' with hq
        · exact ih (P.rank a0) (P.rank_lt_zero v q' a0 a1 h) a0 rfl hs'
        · rw [h] at hs'; obtain ⟨rfl, _, _⟩ := BPStep.query.inj hs'
          exact fun h0 => hq (isZeroForm_eq_true.mpr h0)
      · rename_i val h; rw [h] at hs'; cases hs'
  exact hrec (P.rank v) v rfl hs

private noncomputable def stripZero {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    LinearBP n Out where
  size := P.size
  source := resolveZero P P.source
  step v :=
    match P.step v with
    | .sink val => .sink val
    | .query q c0 c1 =>
      if isZeroForm q then .sink (P.evalAt v 0)
      else .query q (resolveZero P c0) (resolveZero P c1)
  rank := P.rank
  rank_lt_zero v q' a0 a1 h := by
    cases hsu : P.step v with
    | sink val => simp only [hsu] at h; cases h
    | query q c0 c1 =>
      simp only [hsu] at h
      by_cases hq : isZeroForm q = true
      · simp only [hq, ↓reduceIte] at h; cases h
      · simp only [hq] at h
        obtain ⟨_, ha0, _⟩ := BPStep.query.inj h
        rw [← ha0]
        exact (resolveZero_rank_le P c0).trans_lt (P.rank_lt_zero v q c0 c1 hsu)
  rank_lt_one v q' a0 a1 h := by
    cases hsu : P.step v with
    | sink val => simp only [hsu] at h; cases h
    | query q c0 c1 =>
      simp only [hsu] at h
      by_cases hq : isZeroForm q = true
      · simp only [hq, ↓reduceIte] at h; cases h
      · simp only [hq] at h
        obtain ⟨_, _, ha1⟩ := BPStep.query.inj h
        rw [← ha1]
        exact (resolveZero_rank_le P c1).trans_lt (P.rank_lt_one v q c0 c1 hsu)

private theorem stripZero_eval {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (x : Fin n → ZMod 2) : (stripZero P).eval x = P.eval x := by
  have hrec : ∀ r (v : Fin P.size), P.rank v = r →
      (∀ c0 c1, P.step v ≠ .query 0 c0 c1) →
      (stripZero P).evalAt v x = P.evalAt v x := by
    intro r; induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro v hr hvno; subst hr
      cases hs : P.step v with
      | sink val =>
        have hst : (stripZero P).step v = .sink val := by simp [stripZero, hs]
        rw [evalAt_sink (stripZero P) hst, evalAt_sink P hs]
      | query q c0 c1 =>
        have hq0 : isZeroForm q ≠ true := fun h0 => hvno c0 c1 (isZeroForm_eq_true.mp h0 ▸ hs)
        have hst : (stripZero P).step v =
            .query q (resolveZero P c0) (resolveZero P c1) := by
          simp [stripZero, hs, hq0]
        by_cases hqx : q x = 0
        · rw [evalAt_query_zero (stripZero P) hst hqx, evalAt_query_zero P hs hqx]
          have hlt := (resolveZero_rank_le P c0).trans_lt (P.rank_lt_zero v q c0 c1 hs)
          rw [ih _ hlt (resolveZero P c0) rfl (fun a0 a1 ha => resolveZero_ne_zero P c0 ha rfl),
            resolveZero_evalAt]
        · rw [evalAt_query_one (stripZero P) hst hqx, evalAt_query_one P hs hqx]
          have hlt := (resolveZero_rank_le P c1).trans_lt (P.rank_lt_one v q c0 c1 hs)
          rw [ih _ hlt (resolveZero P c1) rfl (fun a0 a1 ha => resolveZero_ne_zero P c1 ha rfl),
            resolveZero_evalAt]
  change (stripZero P).evalAt (resolveZero P P.source) x = P.evalAt P.source x
  rw [hrec _ (resolveZero P P.source) rfl (fun c0 c1 ha => resolveZero_ne_zero P P.source ha rfl),
    resolveZero_evalAt]

private theorem stripZero_step_query {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {w a0 a1 : Fin P.size} {q : LinearForm n}
    (hs : (stripZero P).step w = .query q a0 a1) :
    ∃ c0 c1 : Fin P.size, P.step w = .query q c0 c1 ∧ q ≠ 0 ∧
      a0 = resolveZero P c0 ∧ a1 = resolveZero P c1 := by
  dsimp only [stripZero] at hs
  cases hsu : P.step w with
  | sink val => simp only [hsu] at hs; cases hs
  | query q' c0 c1 =>
    simp only [hsu] at hs
    by_cases hq : isZeroForm q' = true
    · simp only [hq, ↓reduceIte] at hs; cases hs
    · simp only [hq] at hs
      obtain ⟨hqeq, ha0, ha1⟩ := BPStep.query.inj hs
      subst hqeq
      exact ⟨c0, c1, rfl, fun h0 => hq (isZeroForm_eq_true.mpr h0), ha0.symm, ha1.symm⟩

private theorem stripZero_lift_path {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u v : Fin (stripZero P).size} (p : (stripZero P).PathFrom u v) :
    ∃ p' : P.PathFrom u v, ∀ q ∈ p.queries, q ∈ p'.queries := by
  induction p with
  | nil w => exact ⟨@PathFrom.nil _ _ P w, fun q hq => by simp [PathFrom.queries] at hq⟩
  | @step u' w' v' q a0 a1 bz hs hw rest ih =>
    rcases ih with ⟨rest', hrest⟩
    obtain ⟨c0, c1, hsu, _, rfl, rfl⟩ := stripZero_step_query hs
    have hres : P.Reachable (if bz = 0 then c0 else c1) w' := by
      by_cases hbz : bz = 0
      · simp only [hw, hbz, ↓reduceIte]; exact resolveZero_reachable P c0
      · simp only [hw, hbz, ↓reduceIte]; exact resolveZero_reachable P c1
    rcases hres with ⟨pres⟩
    refine ⟨.step q c0 c1 bz hsu rfl (pres.append rest'), fun q0 hq0 => ?_⟩
    simp only [PathFrom.queries, List.mem_cons] at hq0 ⊢
    rcases hq0 with rfl | hq0
    · exact Or.inl rfl
    · have happ : (pres.append rest').queries = pres.queries ++ rest'.queries :=
        PathFrom.queries_append pres rest'
      exact Or.inr (happ ▸ List.mem_append.mpr (Or.inr (hrest q0 hq0)))

private theorem stripZero_reachable_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u v : Fin (stripZero P).size} (h : (stripZero P).Reachable u v) : P.Reachable u v :=
  let ⟨p⟩ := h; ⟨(stripZero_lift_path P p).choose⟩

private theorem stripZero_pre_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) : (stripZero P).Pre v ≤ P.Pre v := by
  dsimp only [Pre]; rw [Submodule.span_le]; rintro q ⟨p, hq⟩
  rcases stripZero_lift_path P p with ⟨p', hp'⟩
  rcases resolveZero_reachable P P.source with ⟨ps⟩
  change P.PathFrom (resolveZero P P.source) v at p'
  exact Submodule.subset_span ⟨ps.append p', by
    simp only [PathFrom.queries_append, List.mem_append]; exact Or.inr (hp' q hq)⟩

private theorem stripZero_post_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) : (stripZero P).Post v ≤ P.Post v := by
  dsimp only [Post]; rw [Submodule.span_le]
  rintro q ⟨w, a0, a1, hr, hs⟩
  obtain ⟨c0, c1, hsu, _, _, _⟩ := stripZero_step_query hs
  exact Submodule.subset_span ⟨w, c0, c1, stripZero_reachable_le P hr, hsu⟩

private theorem stripZero_isStronglyReadOnce {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hs : P.IsStronglyReadOnce) : (stripZero P).IsStronglyReadOnce := fun v =>
  le_antisymm ((inf_le_inf (stripZero_pre_le P v) (stripZero_post_le P v)).trans (hs v).le) bot_le

private theorem stripZero_isWeaklyReadOnce {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hs : P.IsStronglyReadOnce) : (stripZero P).IsWeaklyReadOnce := by
  intro v q a0 a1 hst hq
  obtain ⟨_, _, _, hne, _, _⟩ := stripZero_step_query hst
  have hbot : q ∈ (stripZero P).Pre v ⊓ (stripZero P).Post v :=
    ⟨hq, Submodule.subset_span ⟨v, a0, a1, Reachable.refl _ v, hst⟩⟩
  rw [stripZero_isStronglyReadOnce P hs v, Submodule.mem_bot] at hbot
  exact hne hbot

end StripZero

/-! ### One-Shot Multipath Padding Construction -/

section MultipathConstruction

private noncomputable def edgeSpec {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (b : Bool) :
    Σ len : ℕ, { v : Fin len → LinearForm n //
      len ≤ n ∧ LinearIndependent (ZMod 2) v ∧
      (∀ q c0 c1, P.IsReachable u → P.step u = .query q c0 c1 →
        (P.Pre u ⊔ Submodule.span (ZMod 2) {q}) ⊔
          Submodule.span (ZMod 2) (Set.range v) = P.Pre (if b then c1 else c0) ∧
        Disjoint (P.Pre u ⊔ Submodule.span (ZMod 2) {q})
          (Submodule.span (ZMod 2) (Set.range v))) ∧
      ((¬ P.IsReachable u ∨ ∃ val, P.step u = .sink val) → len = 0) } := by
  classical
  by_cases hu : P.IsReachable u
  · cases hs : P.step u with
    | sink val =>
      refine ⟨0, Fin.elim0, Nat.zero_le n, linearIndependent_empty_type, ?_, fun _ => rfl⟩
      intro q c0 c1 _ hq; cases hq
    | query q c0 c1 =>
      obtain ⟨len, v, hlen, hli, hsup, hdisj⟩ := complData _ _ (pre_edge_le P hu hs b)
      refine ⟨len, v, hlen, hli, ?_, ?_⟩
      · intro q' c0' c1' _ hq'; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hq'; exact ⟨hsup, hdisj⟩
      · rintro (hnu | ⟨val, hval⟩)
        · exact absurd hu hnu
        · cases hval
  · exact ⟨0, Fin.elim0, Nat.zero_le n, linearIndependent_empty_type,
      fun _ _ _ hru _ => absurd hru hu, fun _ => rfl⟩

private noncomputable def edgeLen {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (b : Bool) : ℕ := (edgeSpec P u b).1

private noncomputable def edgeVec {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (b : Bool) : Fin (edgeLen P u b) → LinearForm n := (edgeSpec P u b).2.1

private theorem edgeLen_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (b : Bool) : edgeLen P u b ≤ n := (edgeSpec P u b).2.2.1

private theorem edgeVec_li {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (b : Bool) : LinearIndependent (ZMod 2) (edgeVec P u b) :=
  (edgeSpec P u b).2.2.2.1

private theorem edgeSpec_query {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u c0 c1 : Fin P.size} {q : LinearForm n} (hu : P.IsReachable u)
    (hs : P.step u = .query q c0 c1) (b : Bool) :
    (P.Pre u ⊔ Submodule.span (ZMod 2) {q}) ⊔
      Submodule.span (ZMod 2) (Set.range (edgeVec P u b)) =
      P.Pre (if b then c1 else c0) ∧
    Disjoint (P.Pre u ⊔ Submodule.span (ZMod 2) {q})
      (Submodule.span (ZMod 2) (Set.range (edgeVec P u b))) :=
  (edgeSpec P u b).2.2.2.2.1 q c0 c1 hu hs

private theorem edgeLen_eq_zero_of_not_reach_or_sink {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u : Fin P.size} (b : Bool) (h : ¬ P.IsReachable u ∨ ∃ val, P.step u = .sink val) :
    edgeLen P u b = 0 :=
  (edgeSpec P u b).2.2.2.2.2 h

private inductive RawNode (size : ℕ) (len : Fin size → Bool → ℕ) where
  | orig (v : Fin size)
  | mp (u : Fin size) (b : Bool) (j : Fin (len u b))
  deriving DecidableEq

private def rawNodeEquiv {size : ℕ} {len : Fin size → Bool → ℕ} :
    RawNode size len ≃ Fin size ⊕ (Σ p : Fin size × Bool, Fin (len p.1 p.2)) where
  toFun | .orig v => Sum.inl v | .mp u b j => Sum.inr ⟨(u, b), j⟩
  invFun | Sum.inl v => .orig v | Sum.inr ⟨(u, b), j⟩ => .mp u b j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | ⟨⟨u, b⟩, j⟩ <;> rfl

private instance instFintypeRawNode {size : ℕ} {len : Fin size → Bool → ℕ} :
    Fintype (RawNode size len) := Fintype.ofEquiv _ rawNodeEquiv.symm

private theorem card_rawNode_le {n size : ℕ} {len : Fin size → Bool → ℕ}
    (hlen : ∀ u b, len u b ≤ n) :
    Fintype.card (RawNode size len) ≤ size + 2 * n * size := by
  rw [Fintype.card_congr rawNodeEquiv, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have hsum : (∑ p : Fin size × Bool, Fintype.card (Fin (len p.1 p.2))) ≤ 2 * n * size := by
    calc
      ∑ p : Fin size × Bool, Fintype.card (Fin (len p.1 p.2))
          = ∑ u : Fin size, ∑ b : Bool, len u b := by
            simp only [Fintype.card_fin]; rw [Fintype.sum_prod_type]
      _ ≤ ∑ _u : Fin size, (2 * n) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h0 := hlen u false; have h1 := hlen u true
            simp only [Fintype.sum_bool]; omega
      _ = 2 * n * size := by simp [Nat.mul_comm]
  omega

private def RawNode.isValid {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (len : Fin P.size → Bool → ℕ) : RawNode P.size len → Prop
  | .orig v => P.IsReachable v
  | .mp u _ _ => P.IsReachable u

private abbrev FullNode {n : ℕ} {Out : Type} (P : LinearBP n Out) :=
  { x : RawNode P.size (edgeLen P) // x.isValid P (edgeLen P) }

private noncomputable instance instFintypeFullNode {n : ℕ} {Out : Type}
    (P : LinearBP n Out) : Fintype (FullNode P) := by
  classical
  exact Subtype.fintype _

private theorem fullNode_mp_step {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u : Fin P.size} {b : Bool} (j : Fin (edgeLen P u b)) :
    ∃ q c0 c1, P.step u = .query q c0 c1 := by
  cases hs : P.step u with
  | sink val =>
    have hz := edgeLen_eq_zero_of_not_reach_or_sink P b (Or.inr ⟨val, hs⟩)
    have hlt := j.2; omega
  | query q c0 c1 => exact ⟨q, c0, c1, rfl⟩

private noncomputable def fullNodeTarget {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (b : Bool) (_j : Fin (edgeLen P u b)) : Fin P.size :=
  match P.step u with | .sink _ => u | .query _ a0 a1 => if b then a1 else a0

private theorem fullNodeTarget_eq {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u c0 c1 : Fin P.size} {q : LinearForm n} (hs : P.step u = .query q c0 c1)
    (b : Bool) (j : Fin (edgeLen P u b)) :
    fullNodeTarget P u b j = if b then c1 else c0 := by simp [fullNodeTarget, hs]

private theorem fullNodeTarget_reachable {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u : Fin P.size} (hu : P.IsReachable u) {b : Bool} (j : Fin (edgeLen P u b)) :
    P.IsReachable (fullNodeTarget P u b j) := by
  obtain ⟨q, c0, c1, hs⟩ := fullNode_mp_step j
  rw [fullNodeTarget_eq hs]; rcases hu with ⟨pu⟩
  let bz : ZMod 2 := if b then 1 else 0
  have hbz : (if b then c1 else c0) = if bz = 0 then c0 else c1 := by cases b <;> simp [bz]
  exact ⟨pu.append (.step q c0 c1 bz hs hbz (.nil _))⟩

private noncomputable def fullNodeRawRank {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    RawNode P.size (edgeLen P) → ℕ
  | .orig v => (n + 1) * P.rank v + n
  | .mp u b j => (n + 1) * P.rank (fullNodeTarget P u b j) + n + (edgeLen P u b - j.1)

private noncomputable def fullNodeNext {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)) :
    FullNode P :=
  if hj : j.1 + 1 < edgeLen P u b then ⟨.mp u b ⟨j.1 + 1, hj⟩, hu⟩
  else ⟨.orig (fullNodeTarget P u b j), fullNodeTarget_reachable hu j⟩

private noncomputable def fullNodeBranch {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (q : LinearForm n) (c0 c1 : Fin P.size)
    (hs : P.step u = .query q c0 c1) (b : Bool) : FullNode P :=
  if h0 : 0 < edgeLen P u b then ⟨.mp u b ⟨0, h0⟩, hu⟩
  else
    let bz : ZMod 2 := if b then 1 else 0
    have hbz : (if b then c1 else c0) = if bz = 0 then c0 else c1 := by cases b <;> simp [bz]
    have hreach : P.IsReachable (if b then c1 else c0) := by
      rcases hu with ⟨pu⟩; exact ⟨pu.append (.step q c0 c1 bz hs hbz (.nil _))⟩
    ⟨.orig (if b then c1 else c0), hreach⟩

private theorem fullNodeBranch_eq_mp {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u c0 c1 : Fin P.size} {hu : P.IsReachable u} {q : LinearForm n}
    {hs : P.step u = .query q c0 c1} {b : Bool} (h0 : 0 < edgeLen P u b) :
    fullNodeBranch P u hu q c0 c1 hs b = ⟨.mp u b ⟨0, h0⟩, hu⟩ :=
  Subtype.ext (by simp [fullNodeBranch, h0])

private theorem fullNodeBranch_eq_orig {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u c0 c1 : Fin P.size} {hu : P.IsReachable u} {q : LinearForm n}
    {hs : P.step u = .query q c0 c1} {b : Bool} (h0 : ¬ 0 < edgeLen P u b)
    (ht : P.IsReachable (if b then c1 else c0)) :
    fullNodeBranch P u hu q c0 c1 hs b = ⟨.orig (if b then c1 else c0), ht⟩ :=
  Subtype.ext (by simp [fullNodeBranch, h0])

private theorem fullNodeNext_rank_lt {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)) :
    fullNodeRawRank P (fullNodeNext P u hu b j).1 < fullNodeRawRank P (.mp u b j) := by
  unfold fullNodeNext; split_ifs with hj
  · simp only [fullNodeRawRank]
    obtain ⟨q, c0, c1, hs⟩ := fullNode_mp_step j
    rw [fullNodeTarget_eq hs, fullNodeTarget_eq hs]
    have := j.2; omega
  · simp only [fullNodeRawRank]; have := j.2; omega

private theorem fullNodeBranch_rank_lt {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (q : LinearForm n) (c0 c1 : Fin P.size)
    (hs : P.step u = .query q c0 c1) (b : Bool) :
    fullNodeRawRank P (fullNodeBranch P u hu q c0 c1 hs b).1 < fullNodeRawRank P (.orig u) := by
  have hrk : P.rank (if b then c1 else c0) + 1 ≤ P.rank u := by
    cases b
    · simpa using P.rank_lt_zero u q c0 c1 hs
    · simpa using P.rank_lt_one u q c0 c1 hs
  have hmul : (n + 1) * (P.rank (if b then c1 else c0) + 1) ≤ (n + 1) * P.rank u :=
    Nat.mul_le_mul_left (n + 1) hrk
  by_cases h0 : 0 < edgeLen P u b
  · rw [fullNodeBranch_eq_mp P h0]
    simp only [fullNodeRawRank, Nat.sub_zero, fullNodeTarget_eq hs]
    have hlen := edgeLen_le P u b; nlinarith
  · have hreach : P.IsReachable (if b then c1 else c0) := by
      rcases hu with ⟨pu⟩
      let bz : ZMod 2 := if b then 1 else 0
      have hbz : (if b then c1 else c0) = if bz = 0 then c0 else c1 := by cases b <;> simp [bz]
      exact ⟨pu.append (.step q c0 c1 bz hs hbz (.nil _))⟩
    rw [fullNodeBranch_eq_orig P h0 hreach]
    simp only [fullNodeRawRank]; nlinarith

private noncomputable def fullBPStep {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (e : FullNode P ≃ Fin (Fintype.card (FullNode P))) :
    FullNode P → BPStep n (Fin (Fintype.card (FullNode P))) Out
  | ⟨.orig u, hu⟩ =>
    match hs : P.step u with
    | .sink val => .sink val
    | .query q c0 c1 =>
      .query q (e (fullNodeBranch P u hu q c0 c1 hs false))
        (e (fullNodeBranch P u hu q c0 c1 hs true))
  | ⟨.mp u b j, hu⟩ =>
    .query (edgeVec P u b j) (e (fullNodeNext P u hu b j)) (e (fullNodeNext P u hu b j))

private noncomputable def fullBP {n : ℕ} {Out : Type} (P : LinearBP n Out) : LinearBP n Out :=
  let e : FullNode P ≃ Fin (Fintype.card (FullNode P)) := Fintype.equivFin (FullNode P)
  { size := Fintype.card (FullNode P)
    source := e ⟨.orig P.source, Reachable.refl P P.source⟩
    step := fun v => fullBPStep P e (e.symm v)
    rank := fun v => fullNodeRawRank P (e.symm v).1
    rank_lt_zero := fun v q' a0 a1 h => by
      rcases hv : e.symm v with ⟨raw, hv_valid⟩
      cases raw with
      | orig u =>
        simp only [hv, fullBPStep] at h; split at h
        · cases h
        · rename_i q c0 c1 hs; obtain ⟨_, rfl, _⟩ := BPStep.query.inj h
          simpa [hv] using fullNodeBranch_rank_lt P u hv_valid q c0 c1 hs false
      | mp u b j =>
        simp only [hv, fullBPStep] at h; obtain ⟨_, rfl, _⟩ := BPStep.query.inj h
        simpa [hv] using fullNodeNext_rank_lt P u hv_valid b j
    rank_lt_one := fun v q' a0 a1 h => by
      rcases hv : e.symm v with ⟨raw, hv_valid⟩
      cases raw with
      | orig u =>
        simp only [hv, fullBPStep] at h; split at h
        · cases h
        · rename_i q c0 c1 hs; obtain ⟨_, _, rfl⟩ := BPStep.query.inj h
          simpa [hv] using fullNodeBranch_rank_lt P u hv_valid q c0 c1 hs true
      | mp u b j =>
        simp only [hv, fullBPStep] at h; obtain ⟨_, _, rfl⟩ := BPStep.query.inj h
        simpa [hv] using fullNodeNext_rank_lt P u hv_valid b j }

private noncomputable def ofFullNode {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    FullNode P → Fin (fullBP P).size := Fintype.equivFin (FullNode P)

private noncomputable def toFullNode {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    Fin (fullBP P).size → FullNode P := (Fintype.equivFin (FullNode P)).symm

@[simp] private theorem toFullNode_ofFullNode {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (x : FullNode P) : toFullNode P (ofFullNode P x) = x :=
  (Fintype.equivFin (FullNode P)).symm_apply_apply x

@[simp] private theorem ofFullNode_toFullNode {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin (fullBP P).size) : ofFullNode P (toFullNode P v) = v :=
  (Fintype.equivFin (FullNode P)).apply_symm_apply v

/-! ### Properties of `fullBP P` -/

private theorem fullBP_size_le {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    (fullBP P).size ≤ P.size + 2 * n * P.size :=
  (Fintype.card_subtype_le _).trans (card_rawNode_le (edgeLen_le P))

private noncomputable def nodeProj {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    FullNode P → Fin P.size
  | ⟨.orig v, _⟩ => v
  | ⟨.mp u b j, _⟩ => fullNodeTarget P u b j

private theorem fullBP_step_orig_sink {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u : Fin P.size} (hu : P.IsReachable u) {val : Out} (hval : P.step u = .sink val) :
    (fullBP P).step (ofFullNode P ⟨.orig u, hu⟩) = .sink val := by
  dsimp only [fullBP, ofFullNode]; rw [Equiv.symm_apply_apply]
  simp only [fullBPStep]; split
  · rename_i val' h'; rw [hval] at h'; exact BPStep.sink.inj h'.symm ▸ rfl
  · rename_i q c0 c1 h'; rw [hval] at h'; cases h'

private theorem fullBP_step_orig_query {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u c0 c1 : Fin P.size} (hu : P.IsReachable u) {q : LinearForm n}
    (hq : P.step u = .query q c0 c1) :
    (fullBP P).step (ofFullNode P ⟨.orig u, hu⟩) =
      .query q (ofFullNode P (fullNodeBranch P u hu q c0 c1 hq false))
        (ofFullNode P (fullNodeBranch P u hu q c0 c1 hq true)) := by
  dsimp only [fullBP, ofFullNode]; rw [Equiv.symm_apply_apply]
  simp only [fullBPStep]; split
  · rename_i val' h'; rw [hq] at h'; cases h'
  · rename_i q' a0 a1 h'; rw [hq] at h'; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj h'; rfl

private theorem fullBP_step_mp {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)) :
    (fullBP P).step (ofFullNode P ⟨.mp u b j, hu⟩) =
      .query (edgeVec P u b j)
        (ofFullNode P (fullNodeNext P u hu b j)) (ofFullNode P (fullNodeNext P u hu b j)) := by
  dsimp only [fullBP, ofFullNode]; rw [Equiv.symm_apply_apply]; rfl

private theorem fullBP_evalAt_mp {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b))
    (x : Fin n → ZMod 2) :
    (fullBP P).evalAt (ofFullNode P ⟨.mp u b j, hu⟩) x =
      (fullBP P).evalAt
        (ofFullNode P ⟨.orig (fullNodeTarget P u b j), fullNodeTarget_reachable hu j⟩) x := by
  have hrec : ∀ k (j : Fin (edgeLen P u b)), edgeLen P u b - j.1 = k →
      (fullBP P).evalAt (ofFullNode P ⟨.mp u b j, hu⟩) x =
        (fullBP P).evalAt
          (ofFullNode P ⟨.orig (fullNodeTarget P u b j), fullNodeTarget_reachable hu j⟩) x := by
    intro k; induction k with
    | zero => intro j hj; have := j.2; omega
    | succ k ih =>
      intro j hj
      have hst := fullBP_step_mp P u hu b j
      have hstep_eq : (fullBP P).evalAt (ofFullNode P ⟨.mp u b j, hu⟩) x =
          (fullBP P).evalAt (ofFullNode P (fullNodeNext P u hu b j)) x := by
        by_cases hqx : edgeVec P u b j x = 0
        · exact evalAt_query_zero (fullBP P) hst hqx
        · exact evalAt_query_one (fullBP P) hst hqx
      rw [hstep_eq]; unfold fullNodeNext; split_ifs with hlt
      · obtain ⟨q, c0, c1, hs⟩ := fullNode_mp_step j
        have htar : fullNodeTarget P u b ⟨j.1 + 1, hlt⟩ = fullNodeTarget P u b j := by
          rw [fullNodeTarget_eq hs, fullNodeTarget_eq hs]
        simpa [htar] using ih ⟨j.1 + 1, hlt⟩ (by simp only; omega)
      · rfl
  exact hrec (edgeLen P u b - j.1) j rfl

private theorem fullBP_evalAt_orig {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) (hv : P.IsReachable v) (x : Fin n → ZMod 2) :
    (fullBP P).evalAt (ofFullNode P ⟨.orig v, hv⟩) x = P.evalAt v x := by
  have hrec : ∀ r (v : Fin P.size) (hv : P.IsReachable v), P.rank v = r →
      (fullBP P).evalAt (ofFullNode P ⟨.orig v, hv⟩) x = P.evalAt v x := by
    intro r; induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro v hv hr; subst hr
      cases hs : P.step v with
      | sink val => rw [evalAt_sink (fullBP P) (fullBP_step_orig_sink P hv hs), evalAt_sink P hs]
      | query q c0 c1 =>
        have hst := fullBP_step_orig_query P hv hs
        by_cases hqx : q x = 0
        · rw [evalAt_query_zero (fullBP P) hst hqx, evalAt_query_zero P hs hqx]
          have hc0 : P.IsReachable c0 := by
            rcases hv with ⟨pv⟩; exact ⟨pv.append (.step q c0 c1 0 hs rfl (.nil _))⟩
          have hlt := P.rank_lt_zero v q c0 c1 hs
          by_cases h0 : 0 < edgeLen P v false
          · rw [fullNodeBranch_eq_mp P h0, fullBP_evalAt_mp]
            have htar : fullNodeTarget P v false ⟨0, h0⟩ = c0 := by
              simpa using fullNodeTarget_eq hs false ⟨0, h0⟩
            simpa [htar] using ih (P.rank c0) hlt c0 hc0 rfl
          · rw [fullNodeBranch_eq_orig P h0 (by simpa using hc0)]
            simpa using ih (P.rank c0) hlt c0 hc0 rfl
        · rw [evalAt_query_one (fullBP P) hst hqx, evalAt_query_one P hs hqx]
          have hc1 : P.IsReachable c1 := by
            rcases hv with ⟨pv⟩; exact ⟨pv.append (.step q c0 c1 1 hs (by simp) (.nil _))⟩
          have hlt := P.rank_lt_one v q c0 c1 hs
          by_cases h0 : 0 < edgeLen P v true
          · rw [fullNodeBranch_eq_mp P h0, fullBP_evalAt_mp]
            have htar : fullNodeTarget P v true ⟨0, h0⟩ = c1 := by
              simpa using fullNodeTarget_eq hs true ⟨0, h0⟩
            simpa [htar] using ih (P.rank c1) hlt c1 hc1 rfl
          · rw [fullNodeBranch_eq_orig P h0 (by simpa using hc1)]
            simpa using ih (P.rank c1) hlt c1 hc1 rfl
  exact hrec (P.rank v) v hv rfl

private theorem fullBP_eval {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (x : Fin n → ZMod 2) : (fullBP P).eval x = P.eval x :=
  fullBP_evalAt_orig P P.source (Reachable.refl P P.source) x

private noncomputable def expectedSpace {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    FullNode P → Submodule (ZMod 2) (LinearForm n)
  | ⟨.orig v, _⟩ => P.Pre v
  | ⟨.mp u b j, _⟩ =>
    let q_u := match P.step u with | .sink _ => 0 | .query q _ _ => q
    (P.Pre u ⊔ Submodule.span (ZMod 2) {q_u}) ⊔
      Submodule.span (ZMod 2) (edgeVec P u b '' { i : Fin (edgeLen P u b) | i.1 < j.1 })

private theorem expectedSpace_mp_le_target {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)) :
    expectedSpace P ⟨.mp u b j, hu⟩ ≤ P.Pre (fullNodeTarget P u b j) := by
  obtain ⟨q, c0, c1, hs⟩ := fullNode_mp_step j
  rw [fullNodeTarget_eq hs, ← (edgeSpec_query P hu hs b).1]
  simp only [expectedSpace, hs]
  exact sup_le le_sup_left (le_sup_of_le_right (Submodule.span_mono (Set.image_subset_range _ _)))

private theorem fullBP_step_orig_toFullNode {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {m : Fin (fullBP P).size} {q : LinearForm n} {c0 c1 : Fin (fullBP P).size}
    (hs : (fullBP P).step m = .query q c0 c1) :
    (∃ (u : Fin P.size) (hu : P.IsReachable u) (a0 a1 : Fin P.size)
        (hsu : P.step u = .query q a0 a1),
      toFullNode P m = ⟨.orig u, hu⟩ ∧
      c0 = ofFullNode P (fullNodeBranch P u hu q a0 a1 hsu false) ∧
      c1 = ofFullNode P (fullNodeBranch P u hu q a0 a1 hsu true)) ∨
    (∃ (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)),
      toFullNode P m = ⟨.mp u b j, hu⟩ ∧ q = edgeVec P u b j ∧
      c0 = ofFullNode P (fullNodeNext P u hu b j) ∧
      c1 = ofFullNode P (fullNodeNext P u hu b j)) := by
  cases hm : toFullNode P m with
  | mk raw hm_valid =>
    have hm_eq : m = ofFullNode P ⟨raw, hm_valid⟩ := by rw [← hm, ofFullNode_toFullNode]
    cases raw with
    | orig u =>
      cases hsu : P.step u with
      | sink val => rw [hm_eq, fullBP_step_orig_sink P hm_valid hsu] at hs; cases hs
      | query qu a0 a1 =>
        rw [hm_eq, fullBP_step_orig_query P hm_valid hsu] at hs
        obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs
        exact Or.inl ⟨u, hm_valid, a0, a1, hsu, rfl, rfl, rfl⟩
    | mp u b j =>
      rw [hm_eq, fullBP_step_mp P u hm_valid b j] at hs
      obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs
      exact Or.inr ⟨u, hm_valid, b, j, rfl, rfl, rfl, rfl⟩

private theorem fullBP_step_expectedSpace {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {m w : Fin (fullBP P).size} {q : LinearForm n} {c0 c1 : Fin (fullBP P).size}
    (hs : (fullBP P).step m = .query q c0 c1) (hw : w = c0 ∨ w = c1) :
    expectedSpace P (toFullNode P m) ⊔ Submodule.span (ZMod 2) {q} =
      expectedSpace P (toFullNode P w) := by
  rcases fullBP_step_orig_toFullNode P hs with
    ⟨u, hu, a0, a1, hsu, hm, rfl, rfl⟩ | ⟨u, hu, b, j, hm, rfl, rfl, rfl⟩
  · rw [hm]
    have hbr : ∃ b : Bool, toFullNode P w = fullNodeBranch P u hu q a0 a1 hsu b := by
      rcases hw with rfl | rfl
      · exact ⟨false, toFullNode_ofFullNode P _⟩
      · exact ⟨true, toFullNode_ofFullNode P _⟩
    rcases hbr with ⟨b, hbw⟩; rw [hbw]
    by_cases h0 : 0 < edgeLen P u b
    · rw [fullNodeBranch_eq_mp P h0]; simp only [expectedSpace, hsu]
      have hempty : edgeVec P u b '' { i : Fin (edgeLen P u b) | i.1 < 0 } = ∅ := by ext; simp
      rw [hempty, Submodule.span_empty, sup_bot_eq]
    · have hreach : P.IsReachable (if b then a1 else a0) := by
        rcases hu with ⟨pu⟩
        let bz : ZMod 2 := if b then 1 else 0
        have hbz : (if b then a1 else a0) = if bz = 0 then a0 else a1 := by cases b <;> simp [bz]
        exact ⟨pu.append (.step q a0 a1 bz hsu hbz (.nil _))⟩
      rw [fullNodeBranch_eq_orig P h0 hreach]; simp only [expectedSpace]
      have hspec := (edgeSpec_query P hu hsu b).1
      have hlen0 : edgeLen P u b = 0 := Nat.eq_zero_of_not_pos h0
      have hrange : Set.range (edgeVec P u b) = ∅ := by
        ext; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i; have := i.2; omega
      rw [hrange, Submodule.span_empty, sup_bot_eq] at hspec; exact hspec
  · rw [hm]
    have hw' : toFullNode P w = fullNodeNext P u hu b j := by
      rcases hw with rfl | rfl <;> exact toFullNode_ofFullNode P _
    rw [hw']; unfold fullNodeNext
    obtain ⟨qu, a0, a1, hsu⟩ := fullNode_mp_step j
    split_ifs with hj
    · simp only [expectedSpace, hsu]
      have himg : edgeVec P u b '' { i : Fin (edgeLen P u b) | i.1 < j.1 + 1 } =
          insert (edgeVec P u b j)
            (edgeVec P u b '' { i : Fin (edgeLen P u b) | i.1 < j.1 }) := by
        ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inr ⟨i, hlt, rfl⟩
          · exact Or.inl (congrArg (edgeVec P u b) (Fin.ext heq))
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨j, Nat.lt_succ_self _, rfl⟩
          · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      rw [himg, Submodule.span_insert, sup_assoc,
        sup_comm (Submodule.span (ZMod 2) {edgeVec P u b j})]
    · simp only [expectedSpace, hsu]; rw [fullNodeTarget_eq hsu]
      have hspec := (edgeSpec_query P hu hsu b).1; rw [← hspec]
      have himg : (edgeVec P u b '' { i : Fin (edgeLen P u b) | i.1 < j.1 }) ∪
            {edgeVec P u b j} = Set.range (edgeVec P u b) := by
        ext z; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (⟨i, _, rfl⟩ | rfl) <;> exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩
          rcases Nat.lt_or_eq_of_le (show i.1 ≤ j.1 by have := i.2; omega) with hlt | heq
          · exact Or.inl ⟨i, hlt, rfl⟩
          · exact Or.inr (congrArg (edgeVec P u b) (Fin.ext heq))
      rw [sup_assoc, ← Submodule.span_union, himg]

private theorem fullBP_path_querySpace {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    ∀ k (w : Fin (fullBP P).size) (p : (fullBP P).PathFrom (fullBP P).source w),
      p.length = k → p.querySpace = expectedSpace P (toFullNode P w) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w p hk
    rcases pathFrom_eq_nil_or_append_single p with
      ⟨rfl, hnil⟩ | ⟨m, q, c0, c1, bz, pm, hlen, hsm, hwm, hqm⟩
    · have hsrc : toFullNode P (fullBP P).source =
          ⟨.orig P.source, Reachable.refl P P.source⟩ := toFullNode_ofFullNode P _
      rw [PathFrom.querySpace, hnil]; simp [hsrc, expectedSpace, pre_source_eq_bot]
    · have hw_branch : w = c0 ∨ w = c1 := by rw [hwm]; split_ifs <;> simp
      have ih_m := ih pm.length (hk ▸ hlen) m pm rfl
      have hqs : p.querySpace = pm.querySpace ⊔ Submodule.span (ZMod 2) {q} := by
        rw [PathFrom.querySpace, hqm]
        have hset : { q' | q' ∈ pm.queries ++ [q] } = { q' | q' ∈ pm.queries } ∪ {q} := by
          ext; simp [or_comm]
        rw [hset, Submodule.span_union, PathFrom.querySpace]
      rw [hqs, ih_m]; exact fullBP_step_expectedSpace P hsm hw_branch

private theorem fullBP_reachable_mp_from_orig {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)) :
    (fullBP P).Reachable (ofFullNode P ⟨.orig u, hu⟩) (ofFullNode P ⟨.mp u b j, hu⟩) := by
  obtain ⟨q, c0, c1, hsu⟩ := fullNode_mp_step j
  have hst0 := fullBP_step_orig_query P hu hsu
  have h0_pos : 0 < edgeLen P u b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hreach0 :
      (fullBP P).Reachable (ofFullNode P ⟨.orig u, hu⟩)
        (ofFullNode P ⟨.mp u b ⟨0, h0_pos⟩, hu⟩) := by
    let bz : ZMod 2 := if b then 1 else 0
    have hbr : ofFullNode P ⟨.mp u b ⟨0, h0_pos⟩, hu⟩ =
        if bz = 0 then ofFullNode P (fullNodeBranch P u hu q c0 c1 hsu false)
        else ofFullNode P (fullNodeBranch P u hu q c0 c1 hsu true) := by
      cases b <;> simp [bz, fullNodeBranch_eq_mp P h0_pos]
    exact ⟨.step q _ _ bz hst0 hbr (.nil _)⟩
  have hwalk : ∀ m (hm : m < edgeLen P u b),
      (fullBP P).Reachable (ofFullNode P ⟨.mp u b ⟨0, h0_pos⟩, hu⟩)
        (ofFullNode P ⟨.mp u b ⟨m, hm⟩, hu⟩) := by
    intro m; induction m with
    | zero => intro _hm; exact Reachable.refl _ _
    | succ m ihm =>
      intro hm; have hm0 : m < edgeLen P u b := Nat.lt_of_succ_lt hm
      have hst_m := fullBP_step_mp P u hu b ⟨m, hm0⟩
      have hnext : fullNodeNext P u hu b ⟨m, hm0⟩ = ⟨.mp u b ⟨m + 1, hm⟩, hu⟩ := by
        simp [fullNodeNext, hm]
      exact (ihm hm0).trans
        ⟨.step (edgeVec P u b ⟨m, hm0⟩) _ _ 0 hst_m (by simp [hnext]) (.nil _)⟩
  exact hreach0.trans (hwalk j.1 j.2)

private theorem fullBP_reachable_mp_lt {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool)
    {j1 j2 : Fin (edgeLen P u b)} (hlt : j1.1 ≤ j2.1) :
    (fullBP P).Reachable (ofFullNode P ⟨.mp u b j1, hu⟩) (ofFullNode P ⟨.mp u b j2, hu⟩) := by
  have hrec : ∀ d (j1 : Fin (edgeLen P u b)), j1.1 + d = j2.1 →
      (fullBP P).Reachable (ofFullNode P ⟨.mp u b j1, hu⟩) (ofFullNode P ⟨.mp u b j2, hu⟩) := by
    intro d; induction d with
    | zero =>
      intro j1 hd
      have hj : j1 = j2 := Fin.ext (by omega)
      subst hj; exact Reachable.refl _ _
    | succ d ih =>
      intro j1 hd; have hlt1 : j1.1 + 1 < edgeLen P u b := by have := j2.2; omega
      have hst := fullBP_step_mp P u hu b j1
      have hnext : fullNodeNext P u hu b j1 = ⟨.mp u b ⟨j1.1 + 1, hlt1⟩, hu⟩ := by
        simp [fullNodeNext, hlt1]
      exact Reachable.trans ⟨.step (edgeVec P u b j1) _ _ 0 hst (by simp [hnext]) (.nil _)⟩
        (ih ⟨j1.1 + 1, hlt1⟩ (by simp; omega))
  exact hrec (j2.1 - j1.1) j1 (by omega)

private theorem fullBP_reachable_mp_to_target {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (u : Fin P.size) (hu : P.IsReachable u) (b : Bool) (j : Fin (edgeLen P u b)) :
    (fullBP P).Reachable (ofFullNode P ⟨.mp u b j, hu⟩)
      (ofFullNode P ⟨.orig (fullNodeTarget P u b j), fullNodeTarget_reachable hu j⟩) := by
  have hlen_pos : 0 < edgeLen P u b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  let jlast : Fin (edgeLen P u b) := ⟨edgeLen P u b - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩
  have hlast : j.1 ≤ jlast.1 := by have := j.2; simp only [jlast]; omega
  have hnot : ¬ jlast.1 + 1 < edgeLen P u b := by simp only [jlast]; omega
  have hnext : fullNodeNext P u hu b jlast =
      ⟨.orig (fullNodeTarget P u b jlast), fullNodeTarget_reachable hu jlast⟩ := by
    simp [fullNodeNext, hnot]
  have htar : fullNodeTarget P u b jlast = fullNodeTarget P u b j := by
    obtain ⟨q, c0, c1, hs⟩ := fullNode_mp_step j; rw [fullNodeTarget_eq hs, fullNodeTarget_eq hs]
  refine (fullBP_reachable_mp_lt P u hu b hlast).trans
    ⟨.step (edgeVec P u b jlast) _ _ 0 (fullBP_step_mp P u hu b jlast) ?_ (.nil _)⟩
  simp only [↓reduceIte, hnext, htar]

private theorem fullBP_lift_path {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {u v : Fin P.size} (p : P.PathFrom u v) (hu : P.IsReachable u) (hv : P.IsReachable v) :
    (fullBP P).Reachable (ofFullNode P ⟨.orig u, hu⟩) (ofFullNode P ⟨.orig v, hv⟩) := by
  induction p with
  | nil _ => exact Reachable.refl _ _
  | @step u' w' v' q c0 c1 bz hs hw _rest ih =>
    have hw_reach : P.IsReachable w' := by
      rcases hu with ⟨pu⟩; exact ⟨pu.append (.step q c0 c1 bz hs hw (.nil _))⟩
    have hstep_edge :
        (fullBP P).Reachable (ofFullNode P ⟨.orig u', hu⟩) (ofFullNode P ⟨.orig w', hw_reach⟩) := by
      have hst := fullBP_step_orig_query P hu hs
      by_cases hbz : bz = 0
      · have hw0 : w' = c0 := by simp [hw, hbz]
        by_cases h0 : 0 < edgeLen P u' false
        · have hr1 : (fullBP P).Reachable (ofFullNode P ⟨.orig u', hu⟩)
              (ofFullNode P ⟨.mp u' false ⟨0, h0⟩, hu⟩) :=
            ⟨.step q _ _ bz hst (by simp [hbz, fullNodeBranch_eq_mp P h0]) (.nil _)⟩
          have htar : fullNodeTarget P u' false ⟨0, h0⟩ = w' := by
            simp [fullNodeTarget_eq hs, hw0]
          simpa [htar] using hr1.trans (fullBP_reachable_mp_to_target P u' hu false ⟨0, h0⟩)
        · refine ⟨.step q _ _ bz hst ?_ (.nil _)⟩
          simp only [hbz, ↓reduceIte]
          rw [fullNodeBranch_eq_orig P h0 (by simpa [hw0] using hw_reach)]
          simp [hw0]
      · have hw1 : w' = c1 := by simp [hw, hbz]
        by_cases h0 : 0 < edgeLen P u' true
        · have hr1 : (fullBP P).Reachable (ofFullNode P ⟨.orig u', hu⟩)
              (ofFullNode P ⟨.mp u' true ⟨0, h0⟩, hu⟩) :=
            ⟨.step q _ _ bz hst (by simp [hbz, fullNodeBranch_eq_mp P h0]) (.nil _)⟩
          have htar : fullNodeTarget P u' true ⟨0, h0⟩ = w' := by
            simp [fullNodeTarget_eq hs, hw1]
          simpa [htar] using hr1.trans (fullBP_reachable_mp_to_target P u' hu true ⟨0, h0⟩)
        · refine ⟨.step q _ _ bz hst ?_ (.nil _)⟩
          simp only [hbz, ↓reduceIte]
          rw [fullNodeBranch_eq_orig P h0 (by simpa [hw1] using hw_reach)]
          simp [hw1]
    exact hstep_edge.trans (ih hw_reach hv)

private theorem fullBP_isReachable_all {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (w : Fin (fullBP P).size) : (fullBP P).IsReachable w := by
  rw [(ofFullNode_toFullNode P w).symm]
  cases toFullNode P w with
  | mk raw hv =>
    cases raw with
    | orig v => rcases hv with ⟨p⟩; exact fullBP_lift_path P p (Reachable.refl P P.source) ⟨p⟩
    | mp u b j =>
      rcases hv with ⟨p⟩
      exact (fullBP_lift_path P p (Reachable.refl P P.source) ⟨p⟩).trans
        (fullBP_reachable_mp_from_orig P u ⟨p⟩ b j)

private theorem fullBP_pre_eq {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (w : Fin (fullBP P).size) : (fullBP P).Pre w = expectedSpace P (toFullNode P w) := by
  apply le_antisymm
  · dsimp only [Pre]; rw [Submodule.span_le]
    rintro q ⟨p, hq⟩
    rw [← fullBP_path_querySpace P p.length w p rfl]
    exact Submodule.subset_span hq
  · rcases fullBP_isReachable_all P w with ⟨p⟩
    rw [← fullBP_path_querySpace P p.length w p rfl, PathFrom.querySpace, Submodule.span_le]
    exact fun q hq => Submodule.subset_span ⟨p, hq⟩

private theorem fullBP_isFull {n : ℕ} {Out : Type} (P : LinearBP n Out) : (fullBP P).IsFull := by
  intro w p; rw [fullBP_path_querySpace P p.length w p rfl, fullBP_pre_eq]

private theorem fullBP_isWeaklyReadOnce {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hw : P.IsWeaklyReadOnce) : (fullBP P).IsWeaklyReadOnce := by
  intro w q c0 c1 hs; rw [fullBP_pre_eq]
  rcases fullBP_step_orig_toFullNode P hs with
    ⟨u, hu, a0, a1, hsu, hm, _, _⟩ | ⟨u, hu, b, j, hm, rfl, _, _⟩
  · rw [hm]; simpa [expectedSpace] using hw u q a0 a1 hsu
  · rw [hm]; obtain ⟨qu, a0, a1, hsu⟩ := fullNode_mp_step j; simp only [expectedSpace, hsu]
    exact notMem_sup_span_lt (edgeVec_li P u b) (edgeSpec_query P hu hsu b).2 j

private theorem fullBP_project_path {n : ℕ} {Out : Type} (P : LinearBP n Out)
    {x y : Fin (fullBP P).size} (p : (fullBP P).PathFrom x y) :
    P.Reachable (nodeProj P (toFullNode P x)) (nodeProj P (toFullNode P y)) := by
  induction p with
  | nil _ => exact Reachable.refl _ _
  | @step x' z' y' q c0 c1 bz hs hw _rest ih =>
    have hstep : P.Reachable (nodeProj P (toFullNode P x')) (nodeProj P (toFullNode P z')) := by
      rcases fullBP_step_orig_toFullNode P hs with
        ⟨u, hu, a0, a1, hsu, hx, rfl, rfl⟩ | ⟨u, hu, b, j, hx, _, rfl, rfl⟩
      · rw [hx]
        have htar : nodeProj P (toFullNode P z') = if bz = 0 then a0 else a1 := by
          by_cases hbz : bz = 0
          · have hz_br : toFullNode P z' = fullNodeBranch P u hu q a0 a1 hsu false := by
              simp [hw, hbz]
            rw [hz_br]; simp only [hbz, ↓reduceIte]
            by_cases h0 : 0 < edgeLen P u false
            · rw [fullNodeBranch_eq_mp P h0]
              simpa [nodeProj] using fullNodeTarget_eq hsu false ⟨0, h0⟩
            · have ha0 : P.IsReachable a0 := by
                rcases hu with ⟨pu⟩; exact ⟨pu.append (.step q a0 a1 0 hsu rfl (.nil _))⟩
              rw [fullNodeBranch_eq_orig P h0 (by simpa using ha0)]; simp [nodeProj]
          · have hz_br : toFullNode P z' = fullNodeBranch P u hu q a0 a1 hsu true := by
              simp [hw, hbz]
            rw [hz_br]; simp only [hbz, ↓reduceIte]
            by_cases h0 : 0 < edgeLen P u true
            · rw [fullNodeBranch_eq_mp P h0]
              simpa [nodeProj] using fullNodeTarget_eq hsu true ⟨0, h0⟩
            · have ha1 : P.IsReachable a1 := by
                rcases hu with ⟨pu⟩; exact ⟨pu.append (.step q a0 a1 1 hsu (by simp) (.nil _))⟩
              rw [fullNodeBranch_eq_orig P h0 (by simpa using ha1)]; simp [nodeProj]
        rw [htar]; exact ⟨.step q a0 a1 bz hsu rfl (.nil _)⟩
      · rw [hx]
        have hzn : toFullNode P z' = fullNodeNext P u hu b j := by
          have : z' = ofFullNode P (fullNodeNext P u hu b j) := by rw [hw]; split_ifs <;> rfl
          rw [this, toFullNode_ofFullNode]
        rw [hzn]; unfold fullNodeNext; split_ifs with hlt
        · obtain ⟨qu, a0, a1, hsu⟩ := fullNode_mp_step j
          simp only [nodeProj]; rw [fullNodeTarget_eq hsu, fullNodeTarget_eq hsu]
          exact Reachable.refl _ _
        · exact Reachable.refl _ _
    exact hstep.trans ih

private theorem fullBP_postEff_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin (fullBP P).size) :
    (fullBP P).PostEff v ≤ P.Post (nodeProj P (toFullNode P v)) := by
  dsimp only [PostEff]; rw [Submodule.span_le]
  rintro q ⟨w, c0, c1, ⟨p⟩, hs, hne⟩
  have hpr := fullBP_project_path P p
  rcases fullBP_step_orig_toFullNode P hs with
    ⟨u, hu, a0, a1, hsu, hw, _, _⟩ | ⟨u, hu, b, j, _, _, rfl, rfl⟩
  · refine Submodule.subset_span ⟨u, a0, a1, ?_, hsu⟩; simpa [hw, nodeProj] using hpr
  · exact absurd rfl hne

private theorem fullBP_isEffectivelyStronglyReadOnce {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hs : P.IsStronglyReadOnce) : (fullBP P).IsEffectivelyStronglyReadOnce := by
  intro v; apply le_antisymm _ bot_le
  have hpre : (fullBP P).Pre v ≤ P.Pre (nodeProj P (toFullNode P v)) := by
    rw [fullBP_pre_eq]
    cases hv : toFullNode P v with
    | mk raw hv_valid =>
      cases raw with
      | orig u => exact le_rfl
      | mp u b j => simpa [nodeProj] using expectedSpace_mp_le_target P u hv_valid b j
  exact (inf_le_inf hpre (fullBP_postEff_le P v)).trans (hs (nodeProj P (toFullNode P v))).le

private theorem fullBP_antichain_card_le {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (A : Finset (Fin (fullBP P).size)) (hA : (fullBP P).IsAntichain A) :
    A.card ≤ 2 * P.size := by
  let φ : Fin (fullBP P).size → Fin P.size × Bool := fun v =>
    match (toFullNode P v).1 with | .orig u => (u, false) | .mp u b _ => (u, b)
  have hinj : Set.InjOn φ (A : Set (Fin (fullBP P).size)) := by
    intro v1 hv1 v2 hv2 heq; by_contra hne
    have hnr12 := hA v1 hv1 v2 hv2 hne; have hnr21 := hA v2 hv2 v1 hv1 (Ne.symm hne)
    rcases h1 : toFullNode P v1 with ⟨raw1, valid1⟩
    rcases h2 : toFullNode P v2 with ⟨raw2, valid2⟩
    have hv1_eq : v1 = ofFullNode P ⟨raw1, valid1⟩ := by rw [← h1, ofFullNode_toFullNode]
    have hv2_eq : v2 = ofFullNode P ⟨raw2, valid2⟩ := by rw [← h2, ofFullNode_toFullNode]
    cases raw1 with
    | orig u1 =>
      cases raw2 with
      | orig u2 =>
        simp only [φ, h1, h2, Prod.mk.injEq] at heq; obtain ⟨rfl, _⟩ := heq
        exact hne (by rw [hv1_eq, hv2_eq])
      | mp u2 b2 j2 =>
        simp only [φ, h1, h2, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        have hr := fullBP_reachable_mp_from_orig P u1 valid1 false j2
        rw [← hv1_eq, ← hv2_eq] at hr; exact hnr12 hr
    | mp u1 b1 j1 =>
      cases raw2 with
      | orig u2 =>
        simp only [φ, h1, h2, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        have hr := fullBP_reachable_mp_from_orig P u1 valid2 false j1
        rw [← hv2_eq, ← hv1_eq] at hr; exact hnr21 hr
      | mp u2 b2 j2 =>
        simp only [φ, h1, h2, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rcases Nat.lt_trichotomy j1.1 j2.1 with hlt | heqj | hgt
        · have hr := fullBP_reachable_mp_lt P u1 valid1 b1 hlt.le
          rw [← hv1_eq, ← hv2_eq] at hr; exact hnr12 hr
        · have : j1 = j2 := Fin.ext heqj; subst this; exact hne (by rw [hv1_eq, hv2_eq])
        · have hr := fullBP_reachable_mp_lt P u1 valid1 b1 hgt.le
          rw [← hv2_eq, ← hv1_eq] at hr; exact hnr21 hr
  calc A.card = (A.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin P.size × Bool) := Finset.card_le_univ _
    _ = 2 * P.size := by simp [Fintype.card_prod, Nat.mul_comm]

end MultipathConstruction

/-! ### Lemma 16: Full Weakly and Effectively Strongly Read-Once Linear BPs -/

/-- **Lemma 16 (Weakly read-once)**: every weakly read-once linear branching program `P` of size
`s` can be converted into an equivalent full weakly read-once linear branching program `P'` of size
at most `s + 2 * n * s` in which every antichain has size at most `2 * s`. -/
theorem lemma_16_weaklyReadOnce {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hw : P.IsWeaklyReadOnce) :
    ∃ P' : LinearBP n Out,
      (∀ x, P'.eval x = P.eval x) ∧ P'.IsFull ∧ P'.IsWeaklyReadOnce ∧
      P'.size ≤ P.size + 2 * n * P.size ∧
      (∀ A : Finset (Fin P'.size), P'.IsAntichain A → A.card ≤ 2 * P.size) :=
  ⟨fullBP P, fullBP_eval P, fullBP_isFull P, fullBP_isWeaklyReadOnce P hw,
    fullBP_size_le P, fullBP_antichain_card_le P⟩

/-- **Lemma 16 (Weakly read-once, `1 ≤ n`)**: for `1 ≤ n`, the transformed program has size at
most `3 * n * P.size`. -/
theorem lemma_16_weaklyReadOnce_of_pos {n : ℕ} {Out : Type} (hn : 1 ≤ n)
    (P : LinearBP n Out) (hw : P.IsWeaklyReadOnce) :
    ∃ P' : LinearBP n Out,
      (∀ x, P'.eval x = P.eval x) ∧ P'.IsFull ∧ P'.IsWeaklyReadOnce ∧
      P'.size ≤ 3 * n * P.size ∧
      (∀ A : Finset (Fin P'.size), P'.IsAntichain A → A.card ≤ 2 * P.size) := by
  obtain ⟨P', hev, hfull, hwo, hsz, hant⟩ := lemma_16_weaklyReadOnce P hw
  refine ⟨P', hev, hfull, hwo, ?_, hant⟩
  have h1 : P.size ≤ n * P.size := Nat.le_mul_of_pos_left P.size hn
  calc P'.size ≤ P.size + 2 * n * P.size := hsz
    _ ≤ n * P.size + 2 * n * P.size := by omega
    _ = 3 * n * P.size := by ring

/-- **Lemma 16 (Effectively strongly read-once)**: if `P` is strongly read-once, eliminating
zero-query nodes and applying the multipath construction yields an equivalent full, weakly
read-once, effectively strongly read-once program `P'` of size at most `s + 2 * n * s` with all
antichains of size at most `2 * s`. -/
theorem lemma_16_stronglyReadOnce_effective {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hs : P.IsStronglyReadOnce) :
    ∃ P' : LinearBP n Out,
      (∀ x, P'.eval x = P.eval x) ∧ P'.IsFull ∧ P'.IsWeaklyReadOnce ∧
      P'.IsEffectivelyStronglyReadOnce ∧
      P'.size ≤ P.size + 2 * n * P.size ∧
      (∀ A : Finset (Fin P'.size), P'.IsAntichain A → A.card ≤ 2 * P.size) := by
  let Q := stripZero P
  have hQs : Q.IsStronglyReadOnce := stripZero_isStronglyReadOnce P hs
  have hQw : Q.IsWeaklyReadOnce := stripZero_isWeaklyReadOnce P hs
  refine ⟨fullBP Q, ?_, fullBP_isFull Q, fullBP_isWeaklyReadOnce Q hQw,
    fullBP_isEffectivelyStronglyReadOnce Q hQs, ?_, ?_⟩
  · intro x; rw [fullBP_eval Q x, stripZero_eval P x]
  · simpa [Q, stripZero] using fullBP_size_le Q
  · simpa [Q, stripZero] using fullBP_antichain_card_le Q

/-- **Lemma 16 (Effectively strongly read-once, `1 ≤ n`)**: for `1 ≤ n`, the transformed program
has size at most `3 * n * P.size`. -/
theorem lemma_16_stronglyReadOnce_effective_of_pos {n : ℕ} {Out : Type} (hn : 1 ≤ n)
    (P : LinearBP n Out) (hs : P.IsStronglyReadOnce) :
    ∃ P' : LinearBP n Out,
      (∀ x, P'.eval x = P.eval x) ∧ P'.IsFull ∧ P'.IsWeaklyReadOnce ∧
      P'.IsEffectivelyStronglyReadOnce ∧
      P'.size ≤ 3 * n * P.size ∧
      (∀ A : Finset (Fin P'.size), P'.IsAntichain A → A.card ≤ 2 * P.size) := by
  obtain ⟨P', hev, hfull, hwo, heff, hsz, hant⟩ := lemma_16_stronglyReadOnce_effective P hs
  refine ⟨P', hev, hfull, hwo, heff, ?_, hant⟩
  have h1 : P.size ≤ n * P.size := Nat.le_mul_of_pos_left P.size hn
  calc P'.size ≤ P.size + 2 * n * P.size := hsz
    _ ≤ n * P.size + 2 * n * P.size := by omega
    _ = 3 * n * P.size := by ring

/-! ### Counterexample: Multipath Padding Breaks Literal `IsStronglyReadOnce` -/

section Counterexample

private def bForm (i : Fin 5) : LinearForm 5 := LinearMap.proj i

private def ceStep : Fin 9 → BPStep 5 (Fin 9) (ZMod 2)
  | 0 => .query (bForm 0) 1 2 | 1 => .query (bForm 1) 5 3 | 2 => .query (bForm 1) 5 4
  | 3 => .query (bForm 0 + bForm 3) 8 7 | 4 => .query (bForm 3) 6 8 | 5 => .query (bForm 2) 6 7
  | 6 => .query (bForm 4) 7 8 | 7 => .sink 0 | 8 => .sink 1

private def ceRank : Fin 9 → ℕ
  | 0 => 5 | 1 => 4 | 2 => 4 | 3 => 3 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 0 | 8 => 0

/-- The 9-node strongly read-once `BoolLinearBP 5` witnessing that multipath padding does not
preserve literal `IsStronglyReadOnce`. -/
@[nolint defsWithUnderscore] def counterexampleProg : BoolLinearBP 5 where
  size := 9
  source := 0
  step := ceStep
  rank := ceRank
  rank_lt_zero v _ _ _ h := by fin_cases v <;> simp only [ceStep] at h <;> cases h <;> decide
  rank_lt_one v _ _ _ h := by fin_cases v <;> simp only [ceStep] at h <;> cases h <;> decide

private def ceInsStep (q : LinearForm 5) : Fin 10 → BPStep 5 (Fin 10) (ZMod 2)
  | 0 => .query (bForm 0) 1 2 | 1 => .query (bForm 1) 5 3 | 2 => .query (bForm 1) 5 4
  | 3 => .query (bForm 0 + bForm 3) 8 7 | 4 => .query (bForm 3) 6 8 | 5 => .query (bForm 2) 9 7
  | 6 => .query (bForm 4) 7 8 | 7 => .sink 0 | 8 => .sink 1 | 9 => .query q 6 6

private def ceInsRank : Fin 10 → ℕ
  | 0 => 10 | 1 => 8 | 2 => 8 | 3 => 6 | 4 => 6 | 5 => 4 | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 3

/-- The result of inserting a dummy multipath node querying `q` on the `u → v` (`5 → 6`) edge of
`counterexampleProg`. -/
@[nolint defsWithUnderscore] def insertMultipathOnUV (q : LinearForm 5) : BoolLinearBP 5 where
  size := 10
  source := 0
  step := ceInsStep q
  rank := ceInsRank
  rank_lt_zero v _ _ _ h := by fin_cases v <;> simp only [ceInsStep] at h <;> cases h <;> decide
  rank_lt_one v _ _ _ h := by fin_cases v <;> simp only [ceInsStep] at h <;> cases h <;> decide

private noncomputable def cePreBound : Fin 9 → Submodule (ZMod 2) (LinearForm 5)
  | 0 => ⊥
  | 1 | 2 => Submodule.span (ZMod 2) {bForm 0}
  | 3 | 4 | 5 => Submodule.span (ZMod 2) {bForm 0, bForm 1}
  | 6 => Submodule.span (ZMod 2) {bForm 0, bForm 1, bForm 2, bForm 3}
  | 7 | 8 => ⊤

private noncomputable def cePostBound : Fin 9 → Submodule (ZMod 2) (LinearForm 5)
  | 0 => ⊤
  | 1 => Submodule.span (ZMod 2) {bForm 1, bForm 0 + bForm 3, bForm 2, bForm 4}
  | 2 => Submodule.span (ZMod 2) {bForm 1, bForm 2, bForm 3, bForm 4}
  | 3 => Submodule.span (ZMod 2) {bForm 0 + bForm 3}
  | 4 => Submodule.span (ZMod 2) {bForm 3, bForm 4}
  | 5 => Submodule.span (ZMod 2) {bForm 2, bForm 4}
  | 6 => Submodule.span (ZMod 2) {bForm 4}
  | 7 | 8 => ⊥

private theorem ce_preBound_step {u w c0 c1 : Fin 9} {q : LinearForm 5}
    (hs : ceStep u = .query q c0 c1) (hw : w = c0 ∨ w = c1) :
    cePreBound u ≤ cePreBound w ∧ q ∈ cePreBound w := by
  fin_cases u <;> simp only [ceStep] at hs <;> cases hs <;> rcases hw with rfl | rfl <;>
    refine ⟨?_, ?_⟩
  all_goals dsimp only [cePreBound]
  all_goals first | exact bot_le | exact le_top |
    exact Submodule.span_mono (fun _ h => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto) |
    exact Submodule.mem_top | exact Submodule.subset_span (by simp)

private theorem ce_postBound_step {u w c0 c1 : Fin 9} {q : LinearForm 5}
    (hs : ceStep u = .query q c0 c1) (hw : w = c0 ∨ w = c1) :
    cePostBound w ≤ cePostBound u ∧ q ∈ cePostBound u := by
  fin_cases u <;> simp only [ceStep] at hs <;> cases hs <;> rcases hw with rfl | rfl <;>
    refine ⟨?_, ?_⟩
  all_goals dsimp only [cePostBound]
  all_goals first | exact bot_le | exact le_top |
    exact Submodule.span_mono (fun _ h => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto) |
    exact Submodule.mem_top | exact Submodule.subset_span (by simp)

private theorem ce_pre_le_bound (v : Fin 9) : counterexampleProg.Pre v ≤ cePreBound v := by
  dsimp only [Pre]; rw [Submodule.span_le]; rintro q ⟨p, hq⟩
  have hmem : ∀ u v (p : counterexampleProg.PathFrom u v),
      (∀ z, z ∈ p.queries → z ∈ cePreBound v) ∧ cePreBound u ≤ cePreBound v := by
    intro u v p; induction p with
    | nil _ => exact ⟨fun _ hz => by simp [PathFrom.queries] at hz, le_rfl⟩
    | @step u' w' v' q' c0' c1' b' hs' hw' rest ih =>
      have hw_or : w' = c0' ∨ w' = c1' := by rw [hw']; split_ifs <;> simp
      obtain ⟨hle_step, hq_step⟩ := ce_preBound_step hs' hw_or
      refine ⟨fun z hz => ?_, hle_step.trans ih.2⟩
      simp only [PathFrom.queries, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ih.2 hq_step
      · exact ih.1 z hz
  exact (hmem (0 : Fin 9) v p).1 q hq

private theorem ce_post_le_bound (v : Fin 9) : counterexampleProg.Post v ≤ cePostBound v := by
  have hreach : ∀ u w, counterexampleProg.Reachable u w → cePostBound w ≤ cePostBound u := by
    rintro u w ⟨p⟩; induction p with
    | nil _ => exact le_rfl
    | @step u' w' v' q' c0' c1' b' hs' hw' _rest ih =>
      have hw_or : w' = c0' ∨ w' = c1' := by rw [hw']; split_ifs <;> simp
      exact ih.trans (ce_postBound_step hs' hw_or).1
  dsimp only [Post]; rw [Submodule.span_le]; rintro q ⟨w, c0, c1, hr, hs⟩
  exact hreach v w hr (ce_postBound_step hs (Or.inl rfl)).2

private theorem linearForm_eq_zero_of_single {n : ℕ} (f : LinearForm n)
    (hf : ∀ i : Fin n, f (Pi.single i 1) = 0) : f = 0 := by
  refine LinearMap.ext fun x => ?_
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, hf]

private theorem span_eval_zero_of {n : ℕ} {S : Set (LinearForm n)} {f : LinearForm n}
    (hf : f ∈ Submodule.span (ZMod 2) S) (i : Fin n)
    (hS : ∀ g ∈ S, g (Pi.single i 1) = 0) : f (Pi.single i 1) = 0 :=
  Submodule.span_induction hS (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ _ ha => by simp [ha]) hf

private theorem span_eval_eq_of {n : ℕ} {S : Set (LinearForm n)} {f : LinearForm n}
    (hf : f ∈ Submodule.span (ZMod 2) S) (i j : Fin n)
    (hS : ∀ g ∈ S, g (Pi.single i 1) = g (Pi.single j 1)) :
    f (Pi.single i 1) = f (Pi.single j 1) :=
  Submodule.span_induction hS (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ _ ha => by simp [ha]) hf

private theorem ce_stronglyReadOnce : counterexampleProg.IsStronglyReadOnce := by
  intro v; apply le_antisymm _ bot_le
  refine (inf_le_inf (ce_pre_le_bound v) (ce_post_le_bound v)).trans ?_
  intro f ⟨hf_pre, hf_post⟩; rw [Submodule.mem_bot]
  apply linearForm_eq_zero_of_single; intro i
  fin_cases v
  · dsimp only [cePreBound] at hf_pre
    simp only [SetLike.mem_coe, Submodule.mem_bot] at hf_pre; simp [hf_pre]
  · dsimp only [cePreBound] at hf_pre; dsimp only [cePostBound] at hf_post
    have h03 := span_eval_eq_of hf_post 0 3 (by rintro g (rfl | rfl | rfl | rfl) <;> simp [bForm])
    have hpre : ∀ j : Fin 5, j ≠ 0 → f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_pre j (by rintro g rfl; simp [bForm, hj])
    fin_cases i
    · simpa using h03.trans (hpre 3 (by decide))
    all_goals exact hpre _ (by decide)
  · dsimp only [cePreBound] at hf_pre; dsimp only [cePostBound] at hf_post
    have h0 := span_eval_zero_of hf_post 0 (by rintro g (rfl | rfl | rfl | rfl) <;> simp [bForm])
    have hpre : ∀ j : Fin 5, j ≠ 0 → f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_pre j (by rintro g rfl; simp [bForm, hj])
    fin_cases i <;> first | exact h0 | exact hpre _ (by decide)
  · dsimp only [cePreBound] at hf_pre; dsimp only [cePostBound] at hf_post
    have h03 := span_eval_eq_of hf_post 0 3 (by rintro g rfl; simp [bForm])
    have hpre3 := span_eval_zero_of hf_pre 3 (by rintro g (rfl | rfl) <;> simp [bForm])
    have hpost : ∀ j ∈ ({1, 2, 4} : Finset (Fin 5)), f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_post j (by rintro g rfl; fin_cases j <;> simp [bForm] at hj ⊢)
    fin_cases i <;> first | simpa using h03.trans hpre3 | exact hpost _ (by decide) | exact hpre3
  · dsimp only [cePreBound] at hf_pre; dsimp only [cePostBound] at hf_post
    have hpost : ∀ j ∈ ({0, 1} : Finset (Fin 5)), f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_post j (by rintro g (rfl | rfl) <;> fin_cases j <;> simp [bForm] at hj ⊢)
    have hpre : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)), f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_pre j (by rintro g (rfl | rfl) <;> fin_cases j <;> simp [bForm] at hj ⊢)
    fin_cases i <;> first | exact hpost _ (by decide) | exact hpre _ (by decide)
  · dsimp only [cePreBound] at hf_pre; dsimp only [cePostBound] at hf_post
    have hpost : ∀ j ∈ ({0, 1, 3} : Finset (Fin 5)), f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_post j (by rintro g (rfl | rfl) <;> fin_cases j <;> simp [bForm] at hj ⊢)
    have hpre : ∀ j ∈ ({2, 4} : Finset (Fin 5)), f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_pre j (by rintro g (rfl | rfl) <;> fin_cases j <;> simp [bForm] at hj ⊢)
    fin_cases i <;> first | exact hpost _ (by decide) | exact hpre _ (by decide)
  · dsimp only [cePreBound] at hf_pre; dsimp only [cePostBound] at hf_post
    have hpre4 := span_eval_zero_of hf_pre 4 (by rintro g (rfl | rfl | rfl | rfl) <;> simp [bForm])
    have hpost : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), f (Pi.single j 1) = 0 := fun j hj =>
      span_eval_zero_of hf_post j (by rintro g rfl; fin_cases j <;> simp [bForm] at hj ⊢)
    fin_cases i <;> first | exact hpost _ (by decide) | exact hpre4
  · dsimp only [cePostBound] at hf_post
    simp only [SetLike.mem_coe, Submodule.mem_bot] at hf_post; simp [hf_post]
  · dsimp only [cePostBound] at hf_post
    simp only [SetLike.mem_coe, Submodule.mem_bot] at hf_post; simp [hf_post]

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  match z with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private theorem zmod2_cancel0 (a b c d : ZMod 2) : a + b + (c + d + b) + c + d = a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    (rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> decide)

private theorem zmod2_cancel1 (a b c d : ZMod 2) : b + (a + c + d + b) + c + d = a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    (rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> decide)

private def insNode (q : LinearForm 5) (i : ℕ) (hi : i < 10 := by decide) :
    Fin (insertMultipathOnUV q).size := ⟨i, hi⟩

/-- **Counterexample to Lemma 16's literal multipath-insertion proof**: `counterexampleProg`
is strongly read-once, yet for every `q` completing `Pre(v)` along the `u → v` (`5 → 6`) edge,
inserting a multipath node querying `q` produces a program that is NOT strongly read-once. -/
theorem counterexample_lemma16_multipath_stronglyReadOnce :
    counterexampleProg.IsStronglyReadOnce ∧
    ∀ q : LinearForm 5,
      Submodule.span (ZMod 2)
        {LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, q} =
          counterexampleProg.Pre ⟨6, by decide⟩ →
      ¬ (insertMultipathOnUV q).IsStronglyReadOnce := by
  refine ⟨ce_stronglyReadOnce, fun q hspan hstr => ?_⟩
  have he3_mem_pre6 : bForm 3 ∈ counterexampleProg.Pre ⟨6, by decide⟩ :=
    Submodule.subset_span ⟨.step (bForm 0) (1 : Fin 9) (2 : Fin 9) 1 rfl rfl
      (.step (bForm 1) (5 : Fin 9) (4 : Fin 9) 1 rfl rfl
        (.step (bForm 3) (6 : Fin 9) (8 : Fin 9) 0 rfl rfl (.nil _))), by simp [PathFrom.queries]⟩
  have hq_mem : q ∈ counterexampleProg.Pre ⟨6, by decide⟩ := by
    rw [← hspan]; exact Submodule.subset_span (by simp)
  have hq_le := ce_pre_le_bound ⟨6, by decide⟩ hq_mem
  have hq4 : q (Pi.single 4 1) = 0 :=
    span_eval_zero_of hq_le 4 (by rintro g (rfl | rfl | rfl | rfl) <;> simp [bForm])
  have hq3 : q (Pi.single 3 1) = 1 := (zmod2_cases (q (Pi.single 3 1))).resolve_left fun hz => by
    rw [← hspan] at he3_mem_pre6
    have h0 := span_eval_zero_of he3_mem_pre6 3
      (by rintro g (rfl | rfl | rfl | rfl) <;> simp [hz])
    simp [bForm] at h0
  have hq_decomp : q = q (Pi.single 0 1) • bForm 0 + q (Pi.single 1 1) • bForm 1 +
      q (Pi.single 2 1) • bForm 2 + bForm 3 := by
    refine LinearMap.ext fun x => ?_
    have hx : x = ∑ i : Fin 5, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [Fin.sum_univ_five, bForm, hq3, hq4]; ring
  have he0_ne : bForm 0 ≠ 0 := fun h0 => by
    have := congrArg (fun f : LinearForm 5 => f (Pi.single 0 1)) h0; simp [bForm] at this
  let P := insertMultipathOnUV q
  rcases zmod2_cases (q (Pi.single 0 1)) with h0 | h0
  · have hpre1 : bForm 0 ∈ P.Pre (insNode q 1) := Submodule.subset_span
      ⟨.step (bForm 0) (insNode q 1) (insNode q 2) 0 rfl rfl (.nil _), by simp [PathFrom.queries]⟩
    have hpost1_e1 : bForm 1 ∈ P.Post (insNode q 1) :=
      Submodule.subset_span ⟨insNode q 1, insNode q 5, insNode q 3, Reachable.refl _ _, rfl⟩
    have hpost1_e2 : bForm 2 ∈ P.Post (insNode q 1) := Submodule.subset_span
      ⟨insNode q 5, insNode q 9, insNode q 7,
        ⟨.step (bForm 1) (insNode q 5) (insNode q 3) 0 rfl rfl (.nil _)⟩, rfl⟩
    have hpost1_e03 : bForm 0 + bForm 3 ∈ P.Post (insNode q 1) := Submodule.subset_span
      ⟨insNode q 3, insNode q 8, insNode q 7,
        ⟨.step (bForm 1) (insNode q 5) (insNode q 3) 1 rfl rfl (.nil _)⟩, rfl⟩
    have hpost1_q : q ∈ P.Post (insNode q 1) := Submodule.subset_span
      ⟨insNode q 9, insNode q 6, insNode q 6,
        ⟨.step (bForm 1) (insNode q 5) (insNode q 3) 0 rfl rfl
          (.step (bForm 2) (insNode q 9) (insNode q 7) 0 rfl rfl (.nil _))⟩, rfl⟩
    have hpost1_e0 : bForm 0 ∈ P.Post (insNode q 1) := by
      have heq : bForm 0 = (bForm 0 + bForm 3) + q +
          q (Pi.single 1 1) • bForm 1 + q (Pi.single 2 1) • bForm 2 := by
        nth_rw 1 [hq_decomp]; rw [h0]; refine LinearMap.ext fun x => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, bForm, LinearMap.proj_apply,
          zero_smul, zero_add, smul_eq_mul]
        exact (zmod2_cancel0 (x 0) (x 3) (q (Pi.single 1 1) * x 1) (q (Pi.single 2 1) * x 2)).symm
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hpost1_e03 hpost1_q)
        (Submodule.smul_mem _ _ hpost1_e1)) (Submodule.smul_mem _ _ hpost1_e2)
    have hbot : bForm 0 ∈ P.Pre (insNode q 1) ⊓ P.Post (insNode q 1) := ⟨hpre1, hpost1_e0⟩
    rw [hstr (insNode q 1)] at hbot; exact he0_ne hbot
  · have hpre2 : bForm 0 ∈ P.Pre (insNode q 2) := Submodule.subset_span
      ⟨.step (bForm 0) (insNode q 1) (insNode q 2) 1 rfl rfl (.nil _), by simp [PathFrom.queries]⟩
    have hpost2_e1 : bForm 1 ∈ P.Post (insNode q 2) :=
      Submodule.subset_span ⟨insNode q 2, insNode q 5, insNode q 4, Reachable.refl _ _, rfl⟩
    have hpost2_e2 : bForm 2 ∈ P.Post (insNode q 2) := Submodule.subset_span
      ⟨insNode q 5, insNode q 9, insNode q 7,
        ⟨.step (bForm 1) (insNode q 5) (insNode q 4) 0 rfl rfl (.nil _)⟩, rfl⟩
    have hpost2_e3 : bForm 3 ∈ P.Post (insNode q 2) := Submodule.subset_span
      ⟨insNode q 4, insNode q 6, insNode q 8,
        ⟨.step (bForm 1) (insNode q 5) (insNode q 4) 1 rfl rfl (.nil _)⟩, rfl⟩
    have hpost2_q : q ∈ P.Post (insNode q 2) := Submodule.subset_span
      ⟨insNode q 9, insNode q 6, insNode q 6,
        ⟨.step (bForm 1) (insNode q 5) (insNode q 4) 0 rfl rfl
          (.step (bForm 2) (insNode q 9) (insNode q 7) 0 rfl rfl (.nil _))⟩, rfl⟩
    have hpost2_e0 : bForm 0 ∈ P.Post (insNode q 2) := by
      have heq : bForm 0 = bForm 3 + q +
          q (Pi.single 1 1) • bForm 1 + q (Pi.single 2 1) • bForm 2 := by
        nth_rw 1 [hq_decomp]; rw [h0]; refine LinearMap.ext fun x => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, bForm, LinearMap.proj_apply,
          one_smul, smul_eq_mul]
        exact (zmod2_cancel1 (x 0) (x 3) (q (Pi.single 1 1) * x 1) (q (Pi.single 2 1) * x 2)).symm
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hpost2_e3 hpost2_q)
        (Submodule.smul_mem _ _ hpost2_e1)) (Submodule.smul_mem _ _ hpost2_e2)
    have hbot : bForm 0 ∈ P.Pre (insNode q 2) ⊓ P.Post (insNode q 2) := ⟨hpre2, hpost2_e0⟩
    rw [hstr (insNode q 2)] at hbot; exact he0_ne hbot

end Counterexample

end Papers.lipics_ccc_2022_4
