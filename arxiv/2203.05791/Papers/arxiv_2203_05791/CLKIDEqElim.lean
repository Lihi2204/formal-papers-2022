module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05791.CLKIDDefs

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Cut-Free Derivability of `(=L)` in `CLKID^ω_a`

This file proves that every cut-free `CLKID` proof translates to a cut-free `CLKID^ω_a` proof of
the same conclusion by expanding each standard left equality inference `(=L)` into an
equality-retaining inference `(=L')` followed by a `(Weak)` inference, while preserving finiteness
of the derivation tree, companion matching, cut-freeness, and the global trace condition. All
theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.05791».clkid_cutFree_to_clkida_cutFree`: every cut-free `CLKID` proof yields
  a cut-free `CLKID^ω_a` proof of the same sequent.

## Source correspondence

- `proof-system.tex` (§3.1, lines 30–40),
  `unary_counter_example.tex` (§4.3, proof of `cor:main` item 2),
  `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-! ### Expansion of `(=L)` Nodes into `(=L')` Followed by `(Weak)` -/

private def isEqLNode {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (σ : Node) : Prop :=
  ∃ seq x y t u, D.tree σ = some (seq, .rule (.eqLeft x y t u))

private theorem isEqLNode_child_zero {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree .eqL S Φ} {σ : Node} (h : isEqLNode D σ) :
    (σ ++ [0] ∈ D.dom) ∧ (D.tree (σ ++ [1]) = none) := by
  rcases h with ⟨seq, x, y, t, u, ht⟩
  rcases D.rule_valid σ seq (.eqLeft x y t u) ht with ⟨prems, hprems, hnone, hinst⟩
  rw [clkidRuleInstance_eqLeft_eqL] at hinst
  rcases hinst with ⟨prem, rfl, _⟩
  rcases hprems ⟨0, Nat.zero_lt_one⟩ with ⟨lbl, h0⟩
  exact ⟨(D.mem_dom).mpr (by simp [h0]), hnone⟩

private theorem isEqLNode_child_eq_zero {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree .eqL S Φ} {σ : Node} (h : isEqLNode D σ) {c : ℕ}
    (hc : σ ++ [c] ∈ D.dom) : c = 0 := by
  by_contra hne
  have h1 : (D.tree (σ ++ [1])).isSome :=
    D.child_closed σ c 1 (Nat.pos_of_ne_zero hne) ((D.mem_dom).mp hc)
  rw [(isEqLNode_child_zero h).2] at h1
  simp at h1

private def midSeqOf {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (σ : Node) : Option (Sequent (CLKIDFormula S)) :=
  match D.tree σ, D.tree (σ ++ [0]) with
  | some (_, .rule (.eqLeft _ _ t u)), some (prem, _) =>
      some ⟨insert (.atom (.eq t u)) prem.ant, prem.suc, prem.ant_finite.insert _, prem.suc_finite⟩
  | _, _ => none

private theorem midSeqOf_eq_some {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree .eqL S Φ} {σ : Node} {seq : Sequent (CLKIDFormula S)}
    {x y : ℕ} {t u : S.toLanguage.Term ℕ} (ht : D.tree σ = some (seq, .rule (.eqLeft x y t u))) :
    ∃ prem lbl, D.tree (σ ++ [0]) = some (prem, lbl) ∧
      midSeqOf D σ =
        some ⟨insert (.atom (.eq t u)) prem.ant, prem.suc,
          prem.ant_finite.insert _, prem.suc_finite⟩ := by
  rcases D.rule_valid σ seq (.eqLeft x y t u) ht with ⟨prems, hprems, _, hinst⟩
  rw [clkidRuleInstance_eqLeft_eqL] at hinst
  rcases hinst with ⟨prem, rfl, _⟩
  rcases hprems ⟨0, Nat.zero_lt_one⟩ with ⟨lbl, h0⟩
  exact ⟨prem, lbl, h0, by simp [midSeqOf, ht, h0]⟩

private inductive DecState
  | orig (σ : Node)
  | mid (σ : Node)
  deriving DecidableEq

private noncomputable def encFrom {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) : Node → List ℕ → Node
  | _, [] => []
  | cur, c :: cs => by
      classical
      exact if isEqLNode D cur then
        0 :: c :: encFrom D (cur ++ [c]) cs
      else
        c :: encFrom D (cur ++ [c]) cs

private noncomputable def encNode {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (σ : Node) : Node :=
  encFrom D [] σ

private theorem encFrom_append {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (cur σ₁ σ₂ : List ℕ) :
    encFrom D cur (σ₁ ++ σ₂) = encFrom D cur σ₁ ++ encFrom D (cur ++ σ₁) σ₂ := by
  induction σ₁ generalizing cur with
  | nil => simp [encFrom]
  | cons c cs ih =>
    classical
    simp only [List.cons_append, encFrom]
    split_ifs <;> simp [ih, List.append_assoc]

private theorem encNode_append_singleton_of_isEqL {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {σ : Node} (heq : isEqLNode D σ) (c : ℕ) :
    encNode D (σ ++ [c]) = encNode D σ ++ [0, c] := by
  classical
  rw [encNode, encFrom_append, List.nil_append]
  simp [encFrom, heq, encNode]

private theorem encNode_append_singleton_of_not_isEqL {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {σ : Node} (hneq : ¬isEqLNode D σ) (c : ℕ) :
    encNode D (σ ++ [c]) = encNode D σ ++ [c] := by
  classical
  rw [encNode, encFrom_append, List.nil_append]
  simp [encFrom, hneq, encNode]

private noncomputable def decStep {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) : DecState → ℕ → Option DecState
  | .orig σ, a => by
      classical
      exact if isEqLNode D σ then
        if a = 0 then some (.mid σ) else none
      else if σ ++ [a] ∈ D.dom then
        some (.orig (σ ++ [a]))
      else
        none
  | .mid σ, a => by
      classical
      exact if σ ++ [a] ∈ D.dom then some (.orig (σ ++ [a])) else none

private noncomputable def decNodeFrom {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) : DecState → List ℕ → Option DecState
  | st, [] => some st
  | st, a :: as => (decStep D st a).bind fun st' ↦ decNodeFrom D st' as

private noncomputable def decNode {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (ρ : Node) : Option DecState :=
  decNodeFrom D (.orig []) ρ

private theorem decNodeFrom_append {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (st : DecState) (ρ₁ ρ₂ : List ℕ) :
    decNodeFrom D st (ρ₁ ++ ρ₂) =
      (decNodeFrom D st ρ₁).bind fun st' ↦ decNodeFrom D st' ρ₂ := by
  induction ρ₁ generalizing st with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, decNodeFrom]
    cases decStep D st a <;> simp [ih]

private theorem decNode_append {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (ρ₁ ρ₂ : Node) :
    decNode D (ρ₁ ++ ρ₂) = (decNode D ρ₁).bind fun st ↦ decNodeFrom D st ρ₂ :=
  decNodeFrom_append D (.orig []) ρ₁ ρ₂

private theorem decNode_valid {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {ρ : Node} {st : DecState} (h : decNode D ρ = some st) :
    match st with
    | .orig σ => σ ∈ D.dom ∧ ρ = encNode D σ
    | .mid σ => isEqLNode D σ ∧ ρ = encNode D σ ++ [0] := by
  induction ρ using List.reverseRecOn generalizing st with
  | nil =>
    simp only [decNode, decNodeFrom, Option.some.injEq] at h
    subst h
    exact ⟨(D.mem_dom).mpr D.root_mem, rfl⟩
  | append_singleton ρ' a ih =>
    rw [decNode_append] at h
    cases hρ' : decNode D ρ' with
    | none => simp [hρ'] at h
    | some st₀ =>
      simp only [hρ', Option.bind_some, decNodeFrom, Option.bind_eq_some_iff] at h
      rcases h with ⟨st₁, hstep, hst⟩
      injection hst with hst
      subst hst
      have ih₀ := ih hρ'
      cases st₀ with
      | orig σ =>
        rcases ih₀ with ⟨_, hρ'_eq⟩
        classical
        simp only [decStep] at hstep
        split_ifs at hstep with heq ha hdom
        · injection hstep with hst
          subst hst
          exact ⟨heq, by rw [hρ'_eq, ha]⟩
        · injection hstep with hst
          subst hst
          refine ⟨hdom, ?_⟩
          rw [encNode_append_singleton_of_not_isEqL D heq, hρ'_eq]
      | mid σ =>
        rcases ih₀ with ⟨heq, hρ'_eq⟩
        classical
        simp only [decStep] at hstep
        split_ifs at hstep with hdom
        injection hstep with hst
        subst hst
        refine ⟨hdom, ?_⟩
        rw [encNode_append_singleton_of_isEqL D heq, hρ'_eq, List.append_assoc]
        rfl

private theorem decNode_encNode {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {σ : Node} (h : σ ∈ D.dom) :
    decNode D (encNode D σ) = some (.orig σ) := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton τ c ih =>
    have hτ : τ ∈ D.dom := (D.mem_dom).mpr (D.prefix_closed τ [c] ((D.mem_dom).mp h))
    classical
    by_cases heq : isEqLNode D τ
    · rw [encNode_append_singleton_of_isEqL D heq, decNode_append, ih hτ, Option.bind_some]
      simp [decNodeFrom, decStep, heq, h]
    · rw [encNode_append_singleton_of_not_isEqL D heq, decNode_append, ih hτ, Option.bind_some]
      simp [decNodeFrom, decStep, heq, h]

private theorem decNode_encNode_mid {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {σ : Node} (h : isEqLNode D σ) :
    decNode D (encNode D σ ++ [0]) = some (.mid σ) := by
  rcases h with ⟨seq, x, y, t, u, ht⟩
  have hdom : σ ∈ D.dom := (D.mem_dom).mpr (by simp [ht])
  have heq : isEqLNode D σ := ⟨seq, x, y, t, u, ht⟩
  rw [decNode_append, decNode_encNode D hdom, Option.bind_some]
  classical
  simp [decNodeFrom, decStep, heq]

private noncomputable def expandTree {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (ρ : Node) :
    Option (Sequent (CLKIDFormula S) × CLKIDNodeRule S Φ) :=
  match decNode D ρ with
  | none => none
  | some (.orig σ) => D.tree σ
  | some (.mid σ) => (midSeqOf D σ).map fun s ↦ (s, .rule .weak)

private theorem expandTree_of_none {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {ρ : Node} (h : decNode D ρ = none) :
    expandTree D ρ = none := by
  simp [expandTree, h]

private theorem expandTree_of_orig {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {ρ σ : Node} (h : decNode D ρ = some (.orig σ)) :
    expandTree D ρ = D.tree σ := by
  simp [expandTree, h]

private theorem expandTree_of_mid {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) {ρ σ : Node} (h : decNode D ρ = some (.mid σ)) :
    expandTree D ρ = (midSeqOf D σ).map fun s ↦ (s, .rule .weak) := by
  simp [expandTree, h]

private theorem expandTree_isSome_iff {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) (ρ : Node) :
    (expandTree D ρ).isSome ↔ (decNode D ρ).isSome := by
  cases hd : decNode D ρ with
  | none => simp [expandTree, hd]
  | some st =>
    have hv := decNode_valid D hd
    cases st with
    | orig σ =>
      simp only [expandTree, hd, Option.isSome_some, iff_true]
      exact (D.mem_dom).mp hv.1
    | mid σ =>
      rcases hv.1 with ⟨seq, x, y, t, u, ht⟩
      rcases midSeqOf_eq_some ht with ⟨_, _, _, hm⟩
      simp [expandTree, hd, hm]

private noncomputable def expandDerivationTree {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree .eqL S Φ) : CLKIDDerivationTree .eqLa S Φ where
  tree := expandTree D
  root_mem := by
    rw [expandTree_isSome_iff]
    rfl
  prefix_closed ρ₁ ρ₂ h := by
    rw [expandTree_isSome_iff] at h ⊢
    rw [decNode_append] at h
    cases hd : decNode D ρ₁ with
    | none => simp [hd] at h
    | some _ => rfl
  child_closed ρ n m hmn h := by
    rw [expandTree_isSome_iff] at h ⊢
    rw [decNode_append] at h ⊢
    cases hd : decNode D ρ with
    | none => simp [hd] at h
    | some st =>
      simp only [hd, Option.bind_some, decNodeFrom] at h ⊢
      cases hs : decStep D st n with
      | none => simp [hs] at h
      | some st' =>
        cases st with
        | orig σ =>
          classical
          simp only [decStep] at hs ⊢
          split_ifs at hs with heq hn hdom
          · have hm0 : m = 0 := Nat.le_zero.mp (hn ▸ hmn)
            simp [heq, hm0]
          · have hdom' : σ ++ [m] ∈ D.dom :=
              (D.mem_dom).mpr (D.child_closed σ n m hmn ((D.mem_dom).mp hdom))
            simp [heq, hdom']
        | mid σ =>
          classical
          simp only [decStep] at hs ⊢
          split_ifs at hs with hdom
          have hdom' : σ ++ [m] ∈ D.dom :=
            (D.mem_dom).mpr (D.child_closed σ n m hmn ((D.mem_dom).mp hdom))
          simp [hdom']
  bud_no_child ρ seq h := by
    cases hd : decNode D ρ with
    | none => simp [expandTree, hd] at h
    | some st =>
      cases st with
      | orig σ =>
        simp only [expandTree, hd] at h
        have hnot_eq : ¬isEqLNode D σ := by
          rintro ⟨_, _, _, _, _, ht⟩
          rw [h] at ht
          simp at ht
        have hnone : D.tree (σ ++ [0]) = none := D.bud_no_child σ seq h
        have hndom : σ ++ [0] ∉ D.dom := by simp [CLKIDDerivationTree.mem_dom, hnone]
        classical
        have hd0 : decNode D (ρ ++ [0]) = none := by
          rw [decNode_append, hd, Option.bind_some]
          simp [decNodeFrom, decStep, hnot_eq, hndom]
        simp [expandTree, hd0]
      | mid σ =>
        simp only [expandTree, hd] at h
        cases hm : midSeqOf D σ <;> simp [hm] at h
  rule_valid ρ seq r h := by
    cases hd : decNode D ρ with
    | none => simp [expandTree, hd] at h
    | some st =>
      have hv := decNode_valid D hd
      cases st with
      | orig σ =>
        simp only [expandTree, hd] at h
        by_cases heq : isEqLNode D σ
        · rcases heq with ⟨seq', x, y, t, u, ht⟩
          rw [h] at ht
          injection ht with ht
          rcases Prod.mk.inj ht with ⟨rfl, hr⟩
          injection hr with hr
          subst hr
          have heq' : isEqLNode D σ := ⟨seq, x, y, t, u, h⟩
          rcases D.rule_valid σ seq (.eqLeft x y t u) h with ⟨prems, hprems, _, hinst⟩
          rw [clkidRuleInstance_eqLeft_eqL] at hinst
          rcases hinst with ⟨prem, rfl, base, hca, hcs, hpa, hps⟩
          rcases hprems ⟨0, Nat.zero_lt_one⟩ with ⟨lbl, h0⟩
          let ms : Sequent (CLKIDFormula S) :=
            ⟨insert (.atom (.eq t u)) prem.ant, prem.suc,
              prem.ant_finite.insert _, prem.suc_finite⟩
          have hms : midSeqOf D σ = some ms := by simp [midSeqOf, h, h0, ms]
          have hstep0 : decNode D (ρ ++ [0]) = some (.mid σ) := by
            rw [decNode_append, hd, Option.bind_some]
            classical
            simp [decNodeFrom, decStep, heq']
          have hstep1 : decNode D (ρ ++ [1]) = none := by
            rw [decNode_append, hd, Option.bind_some]
            classical
            simp [decNodeFrom, decStep, heq']
          refine ⟨[ms], ?_, by simp [expandTree, hstep1], ?_⟩
          · intro i
            fin_cases i
            exact ⟨.rule .weak, by simp [expandTree, hstep0, hms]⟩
          · rw [clkidRuleInstance_eqLeft_eqLa]
            refine ⟨ms, rfl, base, hca, hcs, ?_, hps⟩
            simp [ms, hpa]
        · rcases D.rule_valid σ seq r h with ⟨prems, hprems, hnone, hinst⟩
          have hne : ∀ x y t u, r ≠ .eqLeft x y t u := fun x y t u hr ↦
            heq ⟨seq, x, y, t, u, hr ▸ h⟩
          refine ⟨prems, ?_, ?_, clkidRuleInstance_eqL_to_eqLa_of_ne hne hinst⟩
          · intro i
            rcases hprems i with ⟨lbl, hi⟩
            have hdom_i : σ ++ [i.1] ∈ D.dom := (D.mem_dom).mpr (by simp [hi])
            have hstep_i : decNode D (ρ ++ [i.1]) = some (.orig (σ ++ [i.1])) := by
              rw [decNode_append, hd, Option.bind_some]
              classical
              simp [decNodeFrom, decStep, heq, hdom_i]
            exact ⟨lbl, by simp [expandTree, hstep_i, hi]⟩
          · have hndom : σ ++ [prems.length] ∉ D.dom := by
              simp [CLKIDDerivationTree.mem_dom, hnone]
            have hstep_n : decNode D (ρ ++ [prems.length]) = none := by
              rw [decNode_append, hd, Option.bind_some]
              classical
              simp [decNodeFrom, decStep, heq, hndom]
            simp [expandTree, hstep_n]
      | mid σ =>
        rcases hv.1 with ⟨seq₀, x, y, t, u, ht⟩
        rcases midSeqOf_eq_some ht with ⟨prem, lbl, h0, hms⟩
        simp only [expandTree, hd, hms, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          CLKIDNodeRule.rule.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h0_dom : σ ++ [0] ∈ D.dom := (D.mem_dom).mpr (by simp [h0])
        have h1_none : D.tree (σ ++ [1]) = none :=
          (isEqLNode_child_zero ⟨seq₀, x, y, t, u, ht⟩).2
        have h1_ndom : σ ++ [1] ∉ D.dom := by simp [CLKIDDerivationTree.mem_dom, h1_none]
        have hstep0 : decNode D (ρ ++ [0]) = some (.orig (σ ++ [0])) := by
          rw [decNode_append, hd, Option.bind_some]
          classical
          simp [decNodeFrom, decStep, h0_dom]
        have hstep1 : decNode D (ρ ++ [1]) = none := by
          rw [decNode_append, hd, Option.bind_some]
          classical
          simp [decNodeFrom, decStep, h1_ndom]
        refine ⟨[prem], ?_, by simp [expandTree, hstep1], ?_⟩
        · intro i
          fin_cases i
          exact ⟨lbl, by simp [expandTree, hstep0, h0]⟩
        · rw [clkidRuleInstance_weak]
          exact ⟨prem, rfl, Set.subset_insert _ _, Set.Subset.rfl⟩

private theorem exists_interval_of_strictMono {f : ℕ → ℕ} (hf : ∀ m, f m < f (m + 1))
    {p j : ℕ} (hj : f p ≤ j) : ∃ m ≥ p, f m ≤ j ∧ j < f (m + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero => exact ⟨p, le_rfl, le_rfl, hf p⟩
  | succ d ih =>
    rcases ih with ⟨m, hm, hle, hlt⟩
    by_cases h : f p + d + 1 < f (m + 1)
    · exact ⟨m, hm, Nat.le_succ_of_le hle, h⟩
    · have heq : f p + d + 1 = f (m + 1) := by omega
      exact ⟨m + 1, Nat.le_succ_of_le hm, heq ▸ le_rfl, heq ▸ hf (m + 1)⟩

private theorem unique_interval_of_strictMono {f : ℕ → ℕ} (hf : ∀ m, f m < f (m + 1))
    {m₁ m₂ j : ℕ} (h1 : f m₁ ≤ j ∧ j < f (m₁ + 1)) (h2 : f m₂ ≤ j ∧ j < f (m₂ + 1)) :
    m₁ = m₂ := by
  have hmono : StrictMono f := strictMono_nat_of_lt_succ hf
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono.monotone (Nat.add_one_le_iff.mpr hlt)
    omega
  · have := hmono.monotone (Nat.add_one_le_iff.mpr hgt)
    omega

/-! ### Main Cut-Free Translation Theorem from `CLKID` to `CLKID'` -/

/-- Every cut-free `CLKID` proof translates to a cut-free `CLKID'` proof of the same sequent by
expanding each `(=L)` inference into `(=L')` followed by `(Weak)`. -/
theorem clkid_cutFree_to_clkida_cutFree {S : InductiveSignature} {Φ : IndDefSet S}
    {seq : Sequent (CLKIDFormula S)} (h : CutFreeProvableCLKID S Φ seq) :
    CutFreeProvableCLKIDa S Φ seq := by
  rcases (cutFreeProvableCLKID_def S Φ seq).mp h with ⟨P, hroot, hcf⟩
  let D' : CLKIDDerivationTree .eqLa S Φ := expandDerivationTree P.D
  have hD'_tree : ∀ ρ, D'.tree ρ = expandTree P.D ρ := fun _ ↦ rfl
  have hdom_finite : D'.dom.Finite := by
    have hsub : D'.dom ⊆ (encNode P.D '' P.D.dom) ∪
        ((fun σ ↦ encNode P.D σ ++ [0]) '' P.D.dom) := by
      intro ρ hρ
      have hd_some : (decNode P.D ρ).isSome :=
        (expandTree_isSome_iff P.D ρ).mp ((D'.mem_dom).mp hρ)
      rcases Option.isSome_iff_exists.mp hd_some with ⟨st, hd⟩
      have hv := decNode_valid P.D hd
      cases st with
      | orig σ => exact Or.inl ⟨σ, hv.1, hv.2.symm⟩
      | mid σ =>
        rcases hv.1 with ⟨seq₀, x, y, t, u, ht⟩
        exact Or.inr ⟨σ, (P.D.mem_dom).mpr (by simp [ht]), hv.2.symm⟩
    exact ((P.dom_finite.image _).union (P.dom_finite.image _)).subset hsub
  have hbud_orig : ∀ {ρ}, ρ ∈ D'.buds →
      ∃ σ, decNode P.D ρ = some (.orig σ) ∧ σ ∈ P.D.buds := by
    intro ρ hρ
    rcases (D'.mem_buds).mp hρ with ⟨s, hρ⟩
    rw [hD'_tree] at hρ
    cases hd : decNode P.D ρ with
    | none => simp [expandTree_of_none P.D hd] at hρ
    | some st =>
      cases st with
      | orig σ =>
        rw [expandTree_of_orig P.D hd] at hρ
        exact ⟨σ, rfl, (P.D.mem_buds).mpr ⟨s, hρ⟩⟩
      | mid σ =>
        rw [expandTree_of_mid P.D hd] at hρ
        cases hm : midSeqOf P.D σ <;> simp [hm] at hρ
  have henc_inner : ∀ {σ}, σ ∈ P.D.innerNodes → encNode P.D σ ∈ D'.innerNodes := by
    intro σ hσ
    rcases (P.D.mem_innerNodes).mp hσ with ⟨s, r, ht⟩
    have hdom : σ ∈ P.D.dom := (P.D.mem_dom).mpr (by simp [ht])
    refine (D'.mem_innerNodes).mpr ⟨s, r, ?_⟩
    rw [hD'_tree, expandTree_of_orig P.D (decNode_encNode P.D hdom), ht]
  have henc_bud : ∀ {σ}, σ ∈ P.D.buds → encNode P.D σ ∈ D'.buds := by
    intro σ hσ
    rcases (P.D.mem_buds).mp hσ with ⟨s, ht⟩
    have hdom : σ ∈ P.D.dom := (P.D.mem_dom).mpr (by simp [ht])
    refine (D'.mem_buds).mpr ⟨s, ?_⟩
    rw [hD'_tree, expandTree_of_orig P.D (decNode_encNode P.D hdom), ht]
  let P' : CLKIDPreProof .eqLa S Φ :=
    { D := D'
      dom_finite := hdom_finite
      companion := fun ρ hρ ↦
        let σ := Classical.choose (hbud_orig hρ)
        encNode P.D (P.companion σ (Classical.choose_spec (hbud_orig hρ)).2)
      companion_inner := fun ρ hρ ↦
        henc_inner (P.companion_inner _ (Classical.choose_spec (hbud_orig hρ)).2)
      companion_seq := fun ρ hρ ↦ by
        set σ := Classical.choose (hbud_orig hρ)
        have hspec := Classical.choose_spec (hbud_orig hρ)
        set c := P.companion σ hspec.2
        have hc_dom : c ∈ P.D.dom := P.D.innerNodes_subset_dom (P.companion_inner σ hspec.2)
        have hσ_dom : σ ∈ P.D.dom := P.D.buds_subset_dom hspec.2
        have ht_c : D'.tree (encNode P.D c) =
            some (P.D.seqOf hc_dom, P.D.ruleOf hc_dom) := by
          rw [hD'_tree, expandTree_of_orig P.D (decNode_encNode P.D hc_dom),
            P.D.tree_eq_some_seqOf_ruleOf hc_dom]
        have ht_σ : D'.tree ρ = some (P.D.seqOf hσ_dom, P.D.ruleOf hσ_dom) := by
          rw [hD'_tree, expandTree_of_orig P.D hspec.1, P.D.tree_eq_some_seqOf_ruleOf hσ_dom]
        rw [D'.seqOf_eq_of_tree_eq ht_c, D'.seqOf_eq_of_tree_eq ht_σ]
        exact P.companion_seq σ hspec.2 }
  have hcomp_enc : ∀ σ (hσ : σ ∈ P.D.buds) (hρ : encNode P.D σ ∈ D'.buds),
      P'.companion (encNode P.D σ) hρ = encNode P.D (P.companion σ hσ) := by
    intro σ hσ hρ
    have hspec := Classical.choose_spec (hbud_orig hρ)
    have hd_enc := decNode_encNode P.D (P.D.buds_subset_dom hσ)
    have hEq : Classical.choose (hbud_orig hρ) = σ := by
      have h1 := hd_enc.symm.trans hspec.1
      injection h1 with h2
      injection h2 with h3
      exact h3.symm
    change encNode P.D (P.companion (Classical.choose (hbud_orig hρ))
      (Classical.choose_spec (hbud_orig hρ)).2) = encNode P.D (P.companion σ hσ)
    congr 1
    grind
  -- Characterize `P'.unfoldStep` on `encNode` and `mid` nodes
  have hunfold_orig_eqL : ∀ {σ}, isEqLNode P.D σ →
      ∀ c nxt, P'.unfoldStep (encNode P.D σ) c = some nxt →
        c = 0 ∧ nxt = encNode P.D σ ++ [0] := by
    intro σ heq c nxt hstep
    have hdom_c : encNode P.D σ ++ [c] ∈ D'.dom :=
      (P'.unfoldStep_isSome_iff _ _).mp (by simp [hstep])
    have hd_some := (expandTree_isSome_iff P.D (encNode P.D σ ++ [c])).mp ((D'.mem_dom).mp hdom_c)
    rcases heq with ⟨s, x, y, t, u, ht⟩
    have heq' : isEqLNode P.D σ := ⟨s, x, y, t, u, ht⟩
    have hσ_dom : σ ∈ P.D.dom := (P.D.mem_dom).mpr (by simp [ht])
    rw [decNode_append, decNode_encNode P.D hσ_dom, Option.bind_some] at hd_some
    classical
    have hc0 : c = 0 := by
      by_contra hne
      simp [decNodeFrom, decStep, heq', hne] at hd_some
    subst hc0
    have hmid_nbud : encNode P.D σ ++ [0] ∉ D'.buds := by
      intro hb
      rcases (D'.mem_buds).mp hb with ⟨s', hb⟩
      have hd0 := decNode_encNode_mid P.D heq'
      rw [hD'_tree, expandTree, hd0] at hb
      cases hm : midSeqOf P.D σ <;> simp [hm] at hb
    rw [P'.unfoldStep_of_not_mem_buds_of_mem_dom hmid_nbud hdom_c] at hstep
    injection hstep with hstep
    exact ⟨rfl, hstep.symm⟩
  have hunfold_orig_nonEq : ∀ {σ}, σ ∈ P.D.innerNodes → ¬isEqLNode P.D σ →
      ∀ c nxt, P'.unfoldStep (encNode P.D σ) c = some nxt →
        ∃ σ', P.unfoldStep σ c = some σ' ∧ nxt = encNode P.D σ' := by
    intro σ hinner hneq c nxt hstep
    have hσ_dom := P.D.innerNodes_subset_dom hinner
    have hdom_c : encNode P.D σ ++ [c] ∈ D'.dom :=
      (P'.unfoldStep_isSome_iff _ _).mp (by simp [hstep])
    have hd_some := (expandTree_isSome_iff P.D (encNode P.D σ ++ [c])).mp ((D'.mem_dom).mp hdom_c)
    rw [decNode_append, decNode_encNode P.D hσ_dom, Option.bind_some] at hd_some
    classical
    have hσc_dom : σ ++ [c] ∈ P.D.dom := by
      by_contra hnd
      simp [decNodeFrom, decStep, hneq, hnd] at hd_some
    have henc_eq : encNode P.D (σ ++ [c]) = encNode P.D σ ++ [c] :=
      encNode_append_singleton_of_not_isEqL P.D hneq c
    by_cases hbud : σ ++ [c] ∈ P.D.buds
    · have hbud' : encNode P.D σ ++ [c] ∈ D'.buds := henc_eq ▸ henc_bud hbud
      rw [P'.unfoldStep_of_mem_buds hbud'] at hstep
      injection hstep with hstep
      refine ⟨P.companion (σ ++ [c]) hbud, P.unfoldStep_of_mem_buds hbud, ?_⟩
      rw [← hstep]
      have hcomp := hcomp_enc (σ ++ [c]) hbud (henc_eq ▸ hbud')
      simpa [henc_eq] using hcomp
    · have hnbud' : encNode P.D σ ++ [c] ∉ D'.buds := by
        intro hb
        rcases hbud_orig hb with ⟨τ, hdτ, hτb⟩
        have hd2 := decNode_encNode P.D hσc_dom
        rw [henc_eq, hdτ] at hd2
        injection hd2 with h2
        injection h2 with h3
        exact hbud (h3 ▸ hτb)
      rw [P'.unfoldStep_of_not_mem_buds_of_mem_dom hnbud' hdom_c] at hstep
      injection hstep with hstep
      exact ⟨σ ++ [c], P.unfoldStep_of_not_mem_buds_of_mem_dom hbud hσc_dom,
        hstep ▸ henc_eq.symm⟩
  have hunfold_mid : ∀ {σ}, isEqLNode P.D σ →
      ∀ c nxt, P'.unfoldStep (encNode P.D σ ++ [0]) c = some nxt →
        c = 0 ∧ ∃ σ', P.unfoldStep σ 0 = some σ' ∧ nxt = encNode P.D σ' := by
    intro σ heq c nxt hstep
    have hdom_c : (encNode P.D σ ++ [0]) ++ [c] ∈ D'.dom :=
      (P'.unfoldStep_isSome_iff _ _).mp (by simp [hstep])
    have hd_some := (expandTree_isSome_iff P.D _).mp ((D'.mem_dom).mp hdom_c)
    rw [decNode_append, decNode_encNode_mid P.D heq, Option.bind_some] at hd_some
    classical
    have hσc_dom : σ ++ [c] ∈ P.D.dom := by
      by_contra hnd
      simp [decNodeFrom, decStep, hnd] at hd_some
    have hc0 : c = 0 := isEqLNode_child_eq_zero heq hσc_dom
    subst hc0
    have henc_eq : encNode P.D (σ ++ [0]) = (encNode P.D σ ++ [0]) ++ [0] := by
      rw [encNode_append_singleton_of_isEqL P.D heq, List.append_assoc]
      rfl
    by_cases hbud : σ ++ [0] ∈ P.D.buds
    · have hbud' : (encNode P.D σ ++ [0]) ++ [0] ∈ D'.buds := henc_eq ▸ henc_bud hbud
      rw [P'.unfoldStep_of_mem_buds hbud'] at hstep
      injection hstep with hstep
      refine ⟨rfl, P.companion (σ ++ [0]) hbud, P.unfoldStep_of_mem_buds hbud, ?_⟩
      rw [← hstep]
      have hcomp := hcomp_enc (σ ++ [0]) hbud (henc_eq ▸ hbud')
      simpa [henc_eq] using hcomp
    · have hnbud' : (encNode P.D σ ++ [0]) ++ [0] ∉ D'.buds := by
        intro hb
        rcases hbud_orig hb with ⟨τ, hdτ, hτb⟩
        have hd2 := decNode_encNode P.D hσc_dom
        rw [henc_eq, hdτ] at hd2
        injection hd2 with h2
        injection h2 with h3
        exact hbud (h3 ▸ hτb)
      rw [P'.unfoldStep_of_not_mem_buds_of_mem_dom hnbud' hdom_c] at hstep
      injection hstep with hstep
      exact ⟨rfl, σ ++ [0], P.unfoldStep_of_not_mem_buds_of_mem_dom hbud hσc_dom,
        hstep ▸ henc_eq.symm⟩
  -- Global trace condition for `P'.treeUnfolding`
  have hgtc : CLKIDSatisfiesGTC P'.treeUnfolding := by
    rw [clkidSatisfiesGTC_def]
    intro π'
    have hunf' : ∀ i, ∃ v, P'.unfoldNode (π'.nodes i) = some v := fun i ↦
      Option.isSome_iff_exists.mp
        ((P'.unfoldNode_isSome_iff_mem_treeUnfolding_dom _).mpr (π'.mem i))
    choose v hv using hunf'
    have hv_dec : ∀ i, ∃ st, decNode P.D (v i) = some st := fun i ↦
      Option.isSome_iff_exists.mp
        ((expandTree_isSome_iff P.D _).mp
          ((D'.mem_dom).mp (D'.innerNodes_subset_dom (P'.unfoldNode_inner (hv i)))))
    choose st hst using hv_dec
    have hstep' : ∀ i, ∃ c, π'.nodes (i + 1) = π'.nodes i ++ [c] ∧
        P'.unfoldStep (v i) c = some (v (i + 1)) := by
      intro i
      rcases π'.step i with ⟨c, hc⟩
      refine ⟨c, hc, ?_⟩
      have hnext := hv (i + 1)
      rw [hc, P'.unfoldNode_append, hv i, Option.bind_some, CLKIDPreProof.unfoldNodeFrom_cons]
        at hnext
      cases hs : P'.unfoldStep (v i) c with
      | none => simp [hs] at hnext
      | some w =>
        simp only [hs, Option.bind_some, CLKIDPreProof.unfoldNodeFrom_nil,
          Option.some.injEq] at hnext
        rw [hnext]
    have horig_inner : ∀ i σ, st i = .orig σ → σ ∈ P.D.innerNodes := by
      intro i σ hσ
      rcases (D'.mem_innerNodes).mp (P'.unfoldNode_inner (hv i)) with ⟨s, r, ht⟩
      have hd := hst i
      rw [hσ] at hd
      rw [hD'_tree, expandTree, hd] at ht
      exact (P.D.mem_innerNodes).mpr ⟨s, r, ht⟩
    let i₀ : ℕ := match st 0 with | .orig _ => 0 | .mid _ => 1
    have hi₀_orig : ∃ σ, st i₀ = .orig σ := by
      cases h0 : st 0 with
      | orig σ => exact ⟨σ, by simp [i₀, h0]⟩
      | mid σ =>
        have hv0 := decNode_valid P.D (h0 ▸ hst 0)
        rcases hstep' 0 with ⟨c, _, hs⟩
        rw [hv0.2] at hs
        rcases hunfold_mid hv0.1 c (v 1) hs with ⟨_, σ', hs', hv1⟩
        have hdom' := P.D.innerNodes_subset_dom (P.unfoldStep_inner hs')
        have hd1 := hst 1
        rw [hv1, decNode_encNode P.D hdom'] at hd1
        injection hd1 with hd1
        exact ⟨σ', by simp [i₀, h0, hd1.symm]⟩
    let idxStep : ℕ → ℕ := fun cur ↦
      match st cur with
      | .orig σ => by
          classical
          exact if isEqLNode P.D σ then cur + 2 else cur + 1
      | .mid _ => cur + 1
    let idx : ℕ → ℕ := Nat.rec i₀ fun _ cur ↦ idxStep cur
    have hidx_succ : ∀ m, idx (m + 1) = idxStep (idx m) := fun _ ↦ rfl
    have hidx_step : ∀ m, ∃ σ ∈ P.D.innerNodes, st (idx m) = .orig σ := by
      intro m
      induction m with
      | zero =>
        rcases hi₀_orig with ⟨σ, hσ⟩
        exact ⟨σ, horig_inner i₀ σ hσ, hσ⟩
      | succ m ih =>
        rcases ih with ⟨σ, hσ_in, hσ⟩
        have hv_m := decNode_valid P.D (hσ ▸ hst (idx m))
        classical
        by_cases heq : isEqLNode P.D σ
        · have hidx_eq : idx (m + 1) = idx m + 2 := by
            rw [hidx_succ]
            simp [idxStep, hσ, heq]
          rcases hstep' (idx m) with ⟨c₁, _, hs₁⟩
          rw [hv_m.2] at hs₁
          rcases hunfold_orig_eqL heq c₁ _ hs₁ with ⟨_, hv1⟩
          rcases hstep' (idx m + 1) with ⟨c₂, _, hs₂⟩
          rw [hv1] at hs₂
          rcases hunfold_mid heq c₂ _ hs₂ with ⟨_, σ', hs', hv2⟩
          have hσ'_in := P.unfoldStep_inner hs'
          have hd2 := hst (idx m + 2)
          rw [hv2, decNode_encNode P.D (P.D.innerNodes_subset_dom hσ'_in)] at hd2
          injection hd2 with hd2
          exact ⟨σ', hσ'_in, hidx_eq ▸ hd2.symm⟩
        · have hidx_eq : idx (m + 1) = idx m + 1 := by
            rw [hidx_succ]
            simp [idxStep, hσ, heq]
          rcases hstep' (idx m) with ⟨c₁, _, hs₁⟩
          rw [hv_m.2] at hs₁
          rcases hunfold_orig_nonEq hσ_in heq c₁ _ hs₁ with ⟨σ', hs', hv1⟩
          have hσ'_in := P.unfoldStep_inner hs'
          have hd1 := hst (idx m + 1)
          rw [hv1, decNode_encNode P.D (P.D.innerNodes_subset_dom hσ'_in)] at hd1
          injection hd1 with hd1
          exact ⟨σ', hσ'_in, hidx_eq ▸ hd1.symm⟩
    choose u hu_inner hu_st using hidx_step
    have hidx_mono : ∀ m, idx m < idx (m + 1) := by
      intro m
      rw [hidx_succ]
      simp only [idxStep, hu_st m]
      split_ifs <;> omega
    have hu_step : ∀ m, ∃ c, P.unfoldStep (u m) c = some (u (m + 1)) ∧
        ((isEqLNode P.D (u m) →
          idx (m + 1) = idx m + 2 ∧ c = 0 ∧
          π'.nodes (idx m + 1) = π'.nodes (idx m) ++ [0] ∧
          π'.nodes (idx m + 2) = π'.nodes (idx m + 1) ++ [0] ∧
          st (idx m + 1) = .mid (u m)) ∧
        (¬isEqLNode P.D (u m) →
          idx (m + 1) = idx m + 1 ∧
          π'.nodes (idx m + 1) = π'.nodes (idx m) ++ [c])) := by
      intro m
      have hv_m := decNode_valid P.D (hu_st m ▸ hst (idx m))
      classical
      by_cases heq : isEqLNode P.D (u m)
      · have hidx_eq : idx (m + 1) = idx m + 2 := by
          rw [hidx_succ]
          simp [idxStep, hu_st m, heq]
        rcases hstep' (idx m) with ⟨c₁, hc₁, hs₁⟩
        rw [hv_m.2] at hs₁
        rcases hunfold_orig_eqL heq c₁ _ hs₁ with ⟨rfl, hv1⟩
        rcases hstep' (idx m + 1) with ⟨c₂, hc₂, hs₂⟩
        rw [hv1] at hs₂
        rcases hunfold_mid heq c₂ _ hs₂ with ⟨rfl, σ', hs', hv2⟩
        have hd1 := hst (idx m + 1)
        rw [hv1, decNode_encNode_mid P.D heq] at hd1
        injection hd1 with hd1
        have hd2 := hst (idx m + 2)
        rw [hv2, decNode_encNode P.D (P.D.innerNodes_subset_dom (P.unfoldStep_inner hs'))] at hd2
        rw [← hidx_eq, hu_st (m + 1)] at hd2
        injection hd2 with hd2
        injection hd2 with hσ'_eq
        subst hσ'_eq
        exact ⟨0, hs', fun _ ↦ ⟨hidx_eq, rfl, hc₁, hc₂, hd1.symm⟩, fun hne ↦ (hne heq).elim⟩
      · have hidx_eq : idx (m + 1) = idx m + 1 := by
          rw [hidx_succ]
          simp [idxStep, hu_st m, heq]
        rcases hstep' (idx m) with ⟨c₁, hc₁, hs₁⟩
        rw [hv_m.2] at hs₁
        rcases hunfold_orig_nonEq (hu_inner m) heq c₁ _ hs₁ with ⟨σ', hs', hv1⟩
        have hd1 := hst (idx m + 1)
        rw [hv1, decNode_encNode P.D (P.D.innerNodes_subset_dom (P.unfoldStep_inner hs'))] at hd1
        rw [← hidx_eq, hu_st (m + 1)] at hd1
        injection hd1 with hd1
        injection hd1 with hσ'_eq
        subst hσ'_eq
        exact ⟨c₁, hs', fun h0 ↦ (heq h0).elim, fun _ ↦ ⟨hidx_eq, hc₁⟩⟩
    choose c hc_unfold hc_info using hu_step
    let πNodes : ℕ → Node := Nat.rec (u 0) fun m cur ↦ cur ++ [c m]
    have hπNodes_succ : ∀ m, πNodes (m + 1) = πNodes m ++ [c m] := fun _ ↦ rfl
    have hπ_unfold : ∀ m, P.unfoldNode (πNodes m) = some (u m) := by
      intro m
      induction m with
      | zero => exact P.unfoldNode_eq_self_of_inner (hu_inner 0)
      | succ m ih =>
        rw [hπNodes_succ, P.unfoldNode_append, ih, Option.bind_some,
          CLKIDPreProof.unfoldNodeFrom_cons, hc_unfold m, Option.bind_some,
          CLKIDPreProof.unfoldNodeFrom_nil]
    let π : CLKIDInfPath P.treeUnfolding :=
      { nodes := πNodes
        mem := fun m ↦ (P.unfoldNode_isSome_iff_mem_treeUnfolding_dom _).mp
          (by simp [hπ_unfold m])
        step := fun m ↦ ⟨c m, hπNodes_succ m⟩ }
    rcases (clkidSatisfiesGTC_def _).mp P.gtc π with ⟨p, τ, hprog⟩
    rcases (clkidIsInfProgressing_def _ _ _).mp hprog with ⟨htrace, hinf⟩
    rcases (clkidIsInfTrace_def _ _ _).mp htrace with ⟨hmem, htr⟩
    -- Lift `(p, τ)` to tail `idx p` on `π'`
    have hpos_ex : ∀ k, ∃ m ≥ p, idx m ≤ idx p + k ∧ idx p + k < idx (m + 1) := fun k ↦
      exists_interval_of_strictMono hidx_mono (Nat.le_add_right (idx p) k)
    choose pos hpos_ge hpos_le hpos_lt using hpos_ex
    let τ' : ℕ → CLKIDFormula S := fun k ↦
      @ite _ (idx p + k = idx (pos k)) (Nat.decEq _ _) (τ (pos k - p)) (τ (pos k + 1 - p))
    have hτ'_eq : ∀ k, idx p + k = idx (pos k) → τ' k = τ (pos k - p) := fun k hk ↦ by
      simp [τ', hk]
    have hτ'_ne : ∀ k, idx p + k ≠ idx (pos k) → τ' k = τ (pos k + 1 - p) := fun k hk ↦ by
      simp [τ', hk]
    have htree_orig : ∀ m, P'.treeUnfolding.tree (π'.nodes (idx m)) = P.D.tree (u m) := by
      intro m
      rw [P'.treeUnfolding_tree, hv (idx m), Option.bind_some, hD'_tree,
        expandTree_of_orig P.D (hu_st m ▸ hst (idx m))]
    have htree_π : ∀ m, P.treeUnfolding.tree (π.nodes m) = P.D.tree (u m) := by
      intro m
      rw [P.treeUnfolding_tree, hπ_unfold m, Option.bind_some]
    refine ⟨idx p, τ', (clkidIsInfProgressing_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine (clkidIsInfTrace_def _ _ _).mpr ⟨?_, ?_⟩
      · intro k
        set m := pos k with hm
        have hm_ge : m ≥ p := hpos_ge k
        have hle_k : idx m ≤ idx p + k := hm ▸ hpos_le k
        have hlt_k : idx p + k < idx (m + 1) := hm ▸ hpos_lt k
        rcases eq_or_ne (idx p + k) (idx m) with hk | hk
        · have hτ' : τ' k = τ (m - p) := by rw [hτ'_eq k (hm ▸ hk), ← hm]
          rw [hτ']
          have hpm : p + (m - p) = m := Nat.add_sub_cancel' hm_ge
          have hmt := hmem (m - p)
          have hseq_eq : P'.treeUnfolding.seqOf (π'.mem (idx p + k)) =
              P.treeUnfolding.seqOf (π.mem (p + (m - p))) := by
            have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + (m - p)))
            have ht' : P'.treeUnfolding.tree (π'.nodes (idx p + k)) =
                some (P.treeUnfolding.seqOf (π.mem (p + (m - p))),
                  P.treeUnfolding.ruleOf (π.mem (p + (m - p)))) := by
              have h1 : P.D.tree (u m) = P.treeUnfolding.tree (π.nodes (p + (m - p))) := by
                rw [hpm, htree_π]
              rw [hk, htree_orig, h1, ht0]
            exact P'.treeUnfolding.seqOf_eq_of_tree_eq ht'
          rw [hseq_eq]
          exact hmt
        · have hτ' : τ' k = τ (m + 1 - p) := by rw [hτ'_ne k (hm ▸ hk), ← hm]
          rw [hτ']
          by_cases heq : isEqLNode P.D (u m)
          · rcases (hc_info m).1 heq with ⟨hidx_m, hc_m, _, _, hst_mid⟩
            have hk1 : idx p + k = idx m + 1 := by omega
            rcases heq with ⟨seq₀, x, y, t, u₀, ht⟩
            rcases midSeqOf_eq_some ht with ⟨prem, lbl, h0, hms⟩
            have ht' : P'.treeUnfolding.tree (π'.nodes (idx p + k)) =
                some (⟨insert (.atom (.eq t u₀)) prem.ant, prem.suc,
                  prem.ant_finite.insert _, prem.suc_finite⟩, .rule .weak) := by
              rw [P'.treeUnfolding_tree, hk1, hv (idx m + 1), Option.bind_some, hD'_tree,
                expandTree_of_mid P.D (hst_mid ▸ hst (idx m + 1)), hms]
              rfl
            rw [P'.treeUnfolding.seqOf_eq_of_tree_eq ht']
            have hpm1 : p + (m + 1 - p) = m + 1 := by omega
            have hmt := hmem (m + 1 - p)
            have hseq_u1 : P.treeUnfolding.seqOf (π.mem (p + (m + 1 - p))) = prem := by
              have hstep0 := hc_unfold m
              rw [hc_m] at hstep0
              rcases P.unfoldStep_seq hstep0 with ⟨_, hseq0⟩
              have hdom1 := P.D.innerNodes_subset_dom (P.unfoldStep_inner hstep0)
              have hu1_eq : P.D.seqOf hdom1 = prem := by
                rw [hseq0, P.D.seqOf_eq_of_tree_eq h0]
              have ht1 : P.treeUnfolding.tree (π.nodes (p + (m + 1 - p))) =
                  some (prem, P.D.ruleOf hdom1) := by
                rw [hpm1, htree_π, P.D.tree_eq_some_seqOf_ruleOf hdom1, hu1_eq]
              exact P.treeUnfolding.seqOf_eq_of_tree_eq ht1
            rw [hseq_u1] at hmt
            exact ⟨Set.mem_insert_of_mem _ hmt.1, hmt.2⟩
          · rcases (hc_info m).2 heq with ⟨hidx_m, _⟩
            omega
      · intro k
        set m := pos k with hm
        have hm_ge : m ≥ p := hpos_ge k
        have hle_k : idx m ≤ idx p + k := hm ▸ hpos_le k
        have hlt_k : idx p + k < idx (m + 1) := hm ▸ hpos_lt k
        have hpm : p + (m - p) = m := Nat.add_sub_cancel' hm_ge
        have hpm1 : m - p + 1 = m + 1 - p := by omega
        by_cases heq : isEqLNode P.D (u m)
        · rcases (hc_info m).1 heq with ⟨hidx_m, _, hstep_m1, hstep_m2, hst_mid⟩
          rcases eq_or_ne (idx p + k) (idx m) with hk | hk
          · have hpos_next : pos (k + 1) = m :=
              unique_interval_of_strictMono hidx_mono
                ⟨hpos_le (k + 1), hpos_lt (k + 1)⟩
                ⟨by omega, by omega⟩
            have hτk : τ' k = τ (m - p) := by rw [hτ'_eq k (hm ▸ hk), ← hm]
            have hτk1 : τ' (k + 1) = τ (m + 1 - p) := by
              have hne : idx p + (k + 1) ≠ idx (pos (k + 1)) := by rw [hpos_next]; omega
              rw [hτ'_ne (k + 1) hne, hpos_next]
            rcases htr (m - p) with ⟨r, c₀, hrule, _, hts⟩
            have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + (m - p)))
            rw [hrule] at ht0
            have ht_um : P.D.tree (u m) =
                some (P.treeUnfolding.seqOf (π.mem (p + (m - p))), .rule r) := by
              have h1 : P.D.tree (u m) = P.treeUnfolding.tree (π.nodes (p + (m - p))) := by
                rw [hpm, htree_π]
              rw [h1, ht0]
            have ht' : P'.treeUnfolding.tree (π'.nodes (idx p + k)) =
                some (P.treeUnfolding.seqOf (π.mem (p + (m - p))), .rule r) := by
              rw [hk, htree_orig, ht_um]
            rcases heq with ⟨seq₀, x, y, t, u₀, ht_eq⟩
            rw [ht_um] at ht_eq
            injection ht_eq with ht_eq
            have hr_eq : r = .eqLeft x y t u₀ := by
              have h2 := (Prod.mk.inj ht_eq).2
              injection h2
            refine ⟨r, 0, P'.treeUnfolding.ruleOf_eq_of_tree_eq ht', ?_, ?_⟩
            · have hk_succ : idx p + k + 1 = idx m + 1 := by omega
              rw [hk_succ, hk]
              exact hstep_m1
            · rw [hτk, hτk1, ← hpm1, hr_eq]
              simpa [hr_eq] using hts
          · have hk1 : idx p + k = idx m + 1 := by omega
            have hpos_next : pos (k + 1) = m + 1 :=
              unique_interval_of_strictMono hidx_mono
                ⟨hpos_le (k + 1), hpos_lt (k + 1)⟩
                ⟨by omega, by have := hidx_mono (m + 1); omega⟩
            have hτk : τ' k = τ (m + 1 - p) := by rw [hτ'_ne k (hm ▸ hk), ← hm]
            have hτk1 : τ' (k + 1) = τ (m + 1 - p) := by
              have heq_next : idx p + (k + 1) = idx (pos (k + 1)) := by rw [hpos_next]; omega
              rw [hτ'_eq (k + 1) heq_next, hpos_next]
            rcases heq with ⟨seq₀, x, y, t, u₀, ht_eq⟩
            rcases midSeqOf_eq_some ht_eq with ⟨prem, lbl, h0, hms⟩
            have ht' : P'.treeUnfolding.tree (π'.nodes (idx p + k)) =
                some (⟨insert (.atom (.eq t u₀)) prem.ant, prem.suc,
                  prem.ant_finite.insert _, prem.suc_finite⟩, .rule .weak) := by
              rw [P'.treeUnfolding_tree, hk1, hv (idx m + 1), Option.bind_some, hD'_tree,
                expandTree_of_mid P.D (hst_mid ▸ hst (idx m + 1)), hms]
              rfl
            refine ⟨.weak, 0, P'.treeUnfolding.ruleOf_eq_of_tree_eq ht', ?_, ?_⟩
            · have hk_succ : idx p + k + 1 = idx m + 2 := by omega
              rw [hk_succ, hk1]
              exact hstep_m2
            · rw [hτk, hτk1, clkidTraceStep_weak]
        · rcases (hc_info m).2 heq with ⟨hidx_m, hstep_m1⟩
          have hk : idx p + k = idx m := by omega
          have hpos_next : pos (k + 1) = m + 1 :=
            unique_interval_of_strictMono hidx_mono
              ⟨hpos_le (k + 1), hpos_lt (k + 1)⟩
              ⟨by omega, by have := hidx_mono (m + 1); omega⟩
          have hτk : τ' k = τ (m - p) := by rw [hτ'_eq k (hm ▸ hk), ← hm]
          have hτk1 : τ' (k + 1) = τ (m + 1 - p) := by
            have heq_next : idx p + (k + 1) = idx (pos (k + 1)) := by rw [hpos_next]; omega
            rw [hτ'_eq (k + 1) heq_next, hpos_next]
          rcases htr (m - p) with ⟨r, c₀, hrule, hstep_π, hts⟩
          have hc_eq : c₀ = c m := by
            have hstep_π' : πNodes m ++ [c m] = πNodes m ++ [c₀] := by
              change πNodes (p + (m - p) + 1) = πNodes (p + (m - p)) ++ [c₀] at hstep_π
              rw [hpm, hπNodes_succ] at hstep_π
              exact hstep_π
            exact (List.singleton_inj.mp (List.append_cancel_left hstep_π')).symm
          have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + (m - p)))
          rw [hrule] at ht0
          have ht_um : P.D.tree (u m) =
              some (P.treeUnfolding.seqOf (π.mem (p + (m - p))), .rule r) := by
            have h1 : P.D.tree (u m) = P.treeUnfolding.tree (π.nodes (p + (m - p))) := by
              rw [hpm, htree_π]
            rw [h1, ht0]
          have ht' : P'.treeUnfolding.tree (π'.nodes (idx p + k)) =
              some (P.treeUnfolding.seqOf (π.mem (p + (m - p))), .rule r) := by
            rw [hk, htree_orig, ht_um]
          refine ⟨r, c₀, P'.treeUnfolding.ruleOf_eq_of_tree_eq ht', ?_, ?_⟩
          · have hk_succ : idx p + k + 1 = idx m + 1 := by omega
            rw [hk_succ, hk, hc_eq]
            exact hstep_m1
          · rw [hτk, hτk1, ← hpm1]
            exact hts
    · intro N
      rcases hinf N with ⟨k, hk, hpp⟩
      rcases (clkidIsProgressPoint_def _ _ _ _).mp hpp with ⟨r, c₀, hrule, hstep_π, hps⟩
      have hmono : StrictMono idx := strictMono_nat_of_lt_succ hidx_mono
      let k' : ℕ := idx (p + k) - idx p
      have hk'_ge : k' ≥ N := by
        have hdiff : ∀ d, idx p + d ≤ idx (p + d) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 := hidx_mono (p + d)
            rw [show p + (d + 1) = p + d + 1 from (Nat.add_assoc p d 1).symm]
            omega
        have := hdiff k
        omega
      have hk'_add : idx p + k' = idx (p + k) :=
        Nat.add_sub_cancel' (hmono.monotone (Nat.le_add_right p k))
      have hpos_k' : pos k' = p + k :=
        unique_interval_of_strictMono hidx_mono
          ⟨hpos_le k', hpos_lt k'⟩
          ⟨hk'_add ▸ le_rfl, hk'_add ▸ hidx_mono (p + k)⟩
      have hneq_pk : ¬isEqLNode P.D (u (p + k)) := by
        rintro ⟨seq₀, x, y, t, u₀, ht_eq⟩
        have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
        rw [hrule, htree_π] at ht0
        rw [ht0] at ht_eq
        injection ht_eq with ht_eq
        have hr_eq : r = .eqLeft x y t u₀ := by
          have h2 := (Prod.mk.inj ht_eq).2
          injection h2
        subst hr_eq
        exact clkidIsProgressStep_eqLeft x y t u₀ c₀ (τ k) (τ (k + 1)) hps
      rcases (hc_info (p + k)).2 hneq_pk with ⟨hidx_pk, hstep_pk⟩
      have hpos_k'1 : pos (k' + 1) = p + k + 1 :=
        unique_interval_of_strictMono hidx_mono
          ⟨hpos_le (k' + 1), hpos_lt (k' + 1)⟩
          ⟨by omega, by have := hidx_mono (p + k + 1); omega⟩
      have hτk' : τ' k' = τ k := by
        have heq_k' : idx p + k' = idx (pos k') := by rw [hpos_k', hk'_add]
        rw [hτ'_eq k' heq_k', hpos_k', Nat.add_sub_cancel_left]
      have hτk'1 : τ' (k' + 1) = τ (k + 1) := by
        have heq_next : idx p + (k' + 1) = idx (pos (k' + 1)) := by rw [hpos_k'1]; omega
        rw [hτ'_eq (k' + 1) heq_next, hpos_k'1]
        congr 1
        omega
      have hc_eq : c₀ = c (p + k) := by
        have hstep_π' : πNodes (p + k) ++ [c (p + k)] = πNodes (p + k) ++ [c₀] := by
          change πNodes (p + k + 1) = πNodes (p + k) ++ [c₀] at hstep_π
          rw [hπNodes_succ] at hstep_π
          exact hstep_π
        exact (List.singleton_inj.mp (List.append_cancel_left hstep_π')).symm
      have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
      rw [hrule] at ht0
      have ht_upk : P.D.tree (u (p + k)) =
          some (P.treeUnfolding.seqOf (π.mem (p + k)), .rule r) := by
        rw [← htree_π (p + k), ht0]
      have ht' : P'.treeUnfolding.tree (π'.nodes (idx p + k')) =
          some (P.treeUnfolding.seqOf (π.mem (p + k)), .rule r) := by
        rw [hk'_add, htree_orig, ht_upk]
      refine ⟨k', hk'_ge, (clkidIsProgressPoint_def _ _ _ _).mpr ⟨r, c₀,
        P'.treeUnfolding.ruleOf_eq_of_tree_eq ht', ?_, ?_⟩⟩
      · have hk'_succ : idx p + k' + 1 = idx (p + k) + 1 := by omega
        rw [hk'_succ, hk'_add, hc_eq]
        exact hstep_pk
      · rw [hτk', hτk'1]
        exact hps
  -- Verify root sequent and cut-freeness
  refine (cutFreeProvableCLKIDa_def _ _ _).mpr ⟨⟨P', hgtc⟩, ?_, ?_⟩
  · have hroot_dom : [] ∈ P.D.dom := (P.D.mem_dom).mpr P.D.root_mem
    have ht0 : D'.tree [] = some (P.D.rootSeq, P.D.ruleOf hroot_dom) := by
      have ht := P.D.tree_eq_some_seqOf_ruleOf hroot_dom
      rw [P.D.seqOf_nil hroot_dom] at ht
      rw [hD'_tree, expandTree]
      exact ht
    rw [← D'.seqOf_nil ((D'.mem_dom).mpr D'.root_mem), D'.seqOf_eq_of_tree_eq ht0, hroot]
  · rw [CLKIDDerivationTree.isCutFree_def]
    intro ρ s r ht
    change expandTree P.D ρ = some (s, .rule r) at ht
    cases hd : decNode P.D ρ with
    | none => simp [expandTree, hd] at ht
    | some st =>
      cases st with
      | orig σ =>
        rw [expandTree, hd] at ht
        exact (P.D.isCutFree_def.mp hcf) σ s r ht
      | mid σ =>
        rw [expandTree, hd] at ht
        cases hm : midSeqOf P.D σ with
        | none => simp [hm] at ht
        | some ms =>
          simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq,
            CLKIDNodeRule.rule.injEq] at ht
          rw [← ht.2]
          exact CLKIDRuleApp.isCut_weak

end Papers.arxiv_2203_05791
