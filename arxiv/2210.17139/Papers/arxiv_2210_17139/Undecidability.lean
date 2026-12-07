module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.IntuitionisticReduction
public import Papers.arxiv_2210_17139.TMComputationCFG
import Mathlib.Computability.PartrecBasis

/-!
# General Undecidability of Classical and Intuitionistic Grammar Logics

Formalizes the undecidability of classical grammar logics (Fariñas del Cerro and Penttonen,
*Grammar Logics*, 1988, Theorem 3.1) and the resulting undecidability of intuitionistic grammar
logics from Section 6.2 of Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via
Structural Refinement"* (`arXiv:2210.17139v2`), proved entirely under standard Lean axioms via
Turing machine computation-history context-free grammar intersection, free word models, classical
completeness, primitive-recursive Gödel coding, and the faithful modal double-negation reduction.

## Main declarations
* `Papers.arxiv_2210_17139.instPrimcodableClassicalFormula`,
  `Papers.arxiv_2210_17139.instPrimcodableFormula`: Primitive recursive Gödel encodings for
  classical and intuitionistic grammar-logic formulas.
* `Papers.arxiv_2210_17139.undecFormula_kmThm_undecidable`,
  `Papers.arxiv_2210_17139.classical_fixed_logic_undecidable`,
  `Papers.arxiv_2210_17139.classical_general_valid_undecidable`: Undecidability of classical
  grammar logics (`[CerPen88, Theorem 3.1]`) proved under standard Lean axioms.
* `Papers.arxiv_2210_17139.intuitionistic_fixed_logic_undecidable`,
  `Papers.arxiv_2210_17139.intuitionistic_general_thm_undecidable`,
  `Papers.arxiv_2210_17139.intuitionistic_general_valid_undecidable`: Undecidability of
  intuitionistic grammar logics via the computable double-negation reduction.

## Source correspondence
* Section 6.2 cited classical undecidability (`body-6.tex:96, 484`, `[CerPen88, Theorem 3.1]`) ->
  `undecClassicalAxioms`, `undecFormula`, `undecFormula_decomp`,
  `undecFormula_kmThm_undecidable`, `classical_fixed_logic_undecidable`,
  `classical_fixed_valid_undecidable`, `classical_general_thm_undecidable`,
  `classical_general_valid_undecidable`
* Section 6.2 Corollary (`body-6.tex:96, 480-486`) -> `primrec_classicalFormula_ddn`,
  `intuitionistic_fixed_logic_undecidable`, `intuitionistic_general_thm_undecidable`,
  `intuitionistic_general_valid_undecidable`

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2210_17139

/-! ### Multi-Step Computation-History Intersection and Free Word Model -/

section WordModelReduction
private theorem cell_append_head_inj :
    ∀ (u₁ u₂ : List UndecTapeSym) (q₁ q₂ : Option UndecStateSym) (a₁ a₂ : UndecTapeSym)
      (r₁ r₂ : List UndecTapeSym),
      (u₁.map .cell) ++ (UndecTermSym.head q₁ a₁ :: r₁.map .cell) =
        (u₂.map .cell) ++ (UndecTermSym.head q₂ a₂ :: r₂.map .cell) →
      u₁ = u₂ ∧ q₁ = q₂ ∧ a₁ = a₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, _, _, h => by
    injection h with hh hr; injection hh with hq ha
    exact ⟨rfl, hq, ha, List.map_injective_iff.mpr (fun _ _ hc => by injection hc) hr⟩
  | [], _ :: _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, h => by
    injection h with hh; cases hh
  | _ :: u₁, _ :: u₂, q₁, q₂, a₁, a₂, r₁, r₂, h => by
    injection h with hc hrest; injection hc with hc'; subst hc'
    rcases cell_append_head_inj u₁ u₂ q₁ q₂ a₁ a₂ r₁ r₂ hrest with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
private theorem encCfg_inj : Function.Injective undecEncCfg := by
  rintro ⟨L₁, q₁, a₁, R₁⟩ ⟨L₂, q₂, a₂, R₂⟩ h
  rw [undecEncCfg_def, undecEncCfg_def] at h
  simp only [List.append_assoc, List.singleton_append] at h
  rcases cell_append_head_inj L₁.reverse L₂.reverse q₁ q₂ a₁ a₂ R₁ R₂ h with ⟨hL, rfl, rfl, rfl⟩
  cases List.reverse_injective hL; rfl
private def encBlocks (bs : List (List UndecTermSym)) : List UndecTermSym :=
  (bs.map (· ++ [.sep])).flatten
private theorem encBlocks_append (bs₁ bs₂ : List (List UndecTermSym)) :
    encBlocks (bs₁ ++ bs₂) = encBlocks bs₁ ++ encBlocks bs₂ := by
  simp [encBlocks, List.map_append, List.flatten_append]
private theorem sep_split_inj : ∀ (b₁ b₂ rest₁ rest₂ : List UndecTermSym), .sep ∉ b₁ → .sep ∉ b₂ →
      (b₁ ++ [.sep]) ++ rest₁ = (b₂ ++ [.sep]) ++ rest₂ → b₁ = b₂ ∧ rest₁ = rest₂
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, _, hb₂, h => by
    simp only [List.nil_append, List.cons_append] at h; injection h with hx _
    exact False.elim (hb₂ (hx ▸ List.mem_cons_self))
  | _ :: _, [], _, _, hb₁, _, h => by
    simp only [List.nil_append, List.cons_append] at h; injection h with hx _
    exact False.elim (hb₁ (hx.symm ▸ List.mem_cons_self))
  | _ :: b₁, _ :: b₂, rest₁, rest₂, hb₁, hb₂, h => by
    simp only [List.cons_append] at h; injection h with hx htail; subst hx
    rcases sep_split_inj b₁ b₂ rest₁ rest₂ (fun hm => hb₁ (List.mem_cons_of_mem _ hm))
      (fun hm => hb₂ (List.mem_cons_of_mem _ hm)) htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
private theorem encBlocks_inj : ∀ {bs₁ bs₂ : List (List UndecTermSym)}, (∀ b ∈ bs₁, .sep ∉ b) →
      (∀ b ∈ bs₂, .sep ∉ b) → encBlocks bs₁ = encBlocks bs₂ → bs₁ = bs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [encBlocks] at h
  | b₁ :: bs₁, b₂ :: bs₂, h₁, h₂, h => by
    change (b₁ ++ [.sep]) ++ encBlocks bs₁ = (b₂ ++ [.sep]) ++ encBlocks bs₂ at h
    rcases sep_split_inj b₁ b₂ _ _ (h₁ b₁ List.mem_cons_self) (h₂ b₂ List.mem_cons_self) h
      with ⟨rfl, hrest⟩
    rw [encBlocks_inj (fun b hb => h₁ b (List.mem_cons_of_mem _ hb))
      (fun b hb => h₂ b (List.mem_cons_of_mem _ hb)) hrest]
private theorem sld_haltTail_fwd : ∀ (w : List UndecTermSym), UndecDerives [.haltTail] w →
      ∃ R : List UndecTapeSym, w = (R.map .cell) ++ [.sep] := fun w hd => by
  rcases (undecDerives_single_nonterm (by intro _ h; cases h) w).mp hd with ⟨rhs, hm, hr⟩
  rw [mem_undecRulesFor_haltTail] at hm
  rcases hm with rfl | ⟨c, rfl⟩
  · rw [(undecDerives_terms_only [.sep] w).mp hr]; exact ⟨[], rfl⟩
  · rcases (undecDerives_term_cons_iff (.cell c) [.haltTail] w).mp hr with ⟨w', hw', rfl⟩
    have hlt : w'.length < (UndecTermSym.cell c :: w').length := Nat.lt_succ_self _
    rcases sld_haltTail_fwd w' hw' with ⟨R, rfl⟩; exact ⟨c :: R, rfl⟩
termination_by w => w.length
private theorem sld_haltTail_bwd :
    ∀ R : List UndecTapeSym, UndecDerives [.haltTail] ((R.map .cell) ++ [.sep])
  | [] => undecDerives_single_rule (by simp) (.term .sep .nil)
  | c :: R => undecDerives_single_rule (by simp) (.term (.cell c) (sld_haltTail_bwd R))
private theorem sld_haltBlock_fwd : ∀ (w : List UndecTermSym), UndecDerives [.haltBlock] w →
      ∃ C : UndecCfg, C.state = none ∧ w = encBlocks [undecEncCfg C] := fun w hd => by
  rcases (undecDerives_single_nonterm (by intro _ h; cases h) w).mp hd with ⟨rhs, hm, hr⟩
  rw [mem_undecRulesFor_haltBlock] at hm
  rcases hm with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · rcases (undecDerives_term_cons_iff (.head none a) [.haltTail] w).mp hr with ⟨w', hw', rfl⟩
    rcases sld_haltTail_fwd w' hw' with ⟨R, rfl⟩
    exact ⟨⟨[], none, a, R⟩, rfl, by simp [encBlocks, undecEncCfg_def]⟩
  · rcases (undecDerives_term_cons_iff (.cell c) [.haltBlock] w).mp hr with ⟨w', hw', rfl⟩
    have hlt : w'.length < (UndecTermSym.cell c :: w').length := Nat.lt_succ_self _
    rcases sld_haltBlock_fwd w' hw' with ⟨⟨L, _, a, R⟩, rfl, rfl⟩
    exact ⟨⟨L ++ [c], none, a, R⟩, rfl, by simp [encBlocks, undecEncCfg_def]⟩
termination_by w => w.length
private theorem sld_haltBlock_bwd (C : UndecCfg) (hst : C.state = none) :
    UndecDerives [.haltBlock] (encBlocks [undecEncCfg C]) := by
  rcases C with ⟨L, st, a, R⟩; subst hst
  suffices ∀ u : List UndecTapeSym, UndecDerives [.haltBlock]
      ((u.map .cell) ++ [.head none a] ++ (R.map .cell) ++ [.sep]) by
    simpa [encBlocks, undecEncCfg_def, List.append_assoc] using this L.reverse
  intro u; induction u with
  | nil => simpa [List.append_assoc] using
      undecDerives_single_rule (by simp) (.term (.head none a) (sld_haltTail_bwd R))
  | cons c _ ih => exact undecDerives_single_rule (by simp) (.term (.cell c) ih)
private theorem sld_pairSep_iff (b : Bool) (w : List UndecTermSym) :
    UndecDerives [cond b .pEvenTop .pOddTop, .term .sep] w ↔ ∃ C : UndecCfg,
      w = (cond b (undecEncCfg C ++ [.sep] ++ (undecEncCfg (undecCfgStep C)).reverse)
        ((undecEncCfg C).reverse ++ [.sep] ++ undecEncCfg (undecCfgStep C))) ++ [.sep] := by
  have heq : [cond b UndecSym.pEvenTop .pOddTop, .term .sep] =
      ([] : List UndecTermSym).map .term ++ [cond b .pEvenTop .pOddTop] ++
        [UndecTermSym.sep].map .term := rfl
  rw [heq, undecDerives_wrap_iff [] [.sep] (cond b .pEvenTop .pOddTop) w]
  simp only [List.nil_append]
  cases b <;>
    simp only [Bool.cond_false, Bool.cond_true, undecDerives_evenTop_iff,
      undecDerives_oddTop_iff] <;>
    exact ⟨fun ⟨_, ⟨C, hm⟩, hw⟩ => ⟨C, hw.trans (congrArg (· ++ _) hm)⟩,
      fun ⟨C, hw⟩ => ⟨_, ⟨C, rfl⟩, hw⟩⟩
private theorem sld_s1_fwd : ∀ (w : List UndecTermSym), UndecDerives [.s1] w →
      ∃ (pairs : List UndecCfg) (C_end : UndecCfg), pairs ≠ [] ∧ C_end.state = none ∧
        w = encBlocks ((pairs.flatMap fun A =>
          [undecEncCfg A, (undecEncCfg (undecCfgStep A)).reverse]) ++ [undecEncCfg C_end]) :=
  fun w hd => by
  rcases (undecDerives_single_nonterm (by intro _ h; cases h) w).mp hd with ⟨rhs, hm, hr⟩
  simp only [undecRulesFor_s1, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rcases undecDerives_append_inv [.pEvenTop, .term .sep] [.haltBlock] hr with
      ⟨w₁, w₂, h₁, h₂, rfl⟩
    rcases (sld_pairSep_iff true w₁).mp h₁ with ⟨A, rfl⟩
    rcases sld_haltBlock_fwd w₂ h₂ with ⟨C_end, hst, rfl⟩
    exact ⟨[A], C_end, by simp, hst, by simp [encBlocks, List.append_assoc]⟩
  · rcases undecDerives_append_inv [.pEvenTop, .term .sep] [.s1] hr with ⟨w₁, w₂, h₁, h₂, rfl⟩
    rcases (sld_pairSep_iff true w₁).mp h₁ with ⟨A, rfl⟩
    have hlt : w₂.length < ((undecEncCfg A ++ [UndecTermSym.sep] ++
        (undecEncCfg (undecCfgStep A)).reverse) ++ [UndecTermSym.sep] ++ w₂).length := by
      simp; omega
    rcases sld_s1_fwd w₂ h₂ with ⟨pairs, C_end, _, hst, rfl⟩
    exact ⟨A :: pairs, C_end, by simp, hst, by simp [encBlocks, List.append_assoc]⟩
termination_by w => w.length
private theorem sld_s1_bwd :
    ∀ (pairs : List UndecCfg) (C_end : UndecCfg), pairs ≠ [] → C_end.state = none →
      UndecDerives [.s1] (encBlocks ((pairs.flatMap fun A =>
        [undecEncCfg A, (undecEncCfg (undecCfgStep A)).reverse]) ++ [undecEncCfg C_end]))
  | [], _, hne, _ => False.elim (hne rfl)
  | [A], C_end, _, hst => by
    simpa [encBlocks, List.append_assoc] using undecDerives_single_rule (by simp)
      (undecDerives_append ((sld_pairSep_iff true _).mpr ⟨A, rfl⟩) (sld_haltBlock_bwd C_end hst))
  | A :: A' :: rest, C_end, _, hst => by
    simpa [encBlocks, List.append_assoc] using undecDerives_single_rule (by simp)
      (undecDerives_append ((sld_pairSep_iff true _).mpr ⟨A, rfl⟩)
        (sld_s1_bwd (A' :: rest) C_end (by simp) hst))
private theorem sld_s2_fwd : ∀ (w : List UndecTermSym), UndecDerives [.s2] w →
      ∃ odds : List UndecCfg, odds ≠ [] ∧ w = encBlocks (odds.flatMap fun B =>
          [(undecEncCfg B).reverse, undecEncCfg (undecCfgStep B)]) := fun w hd => by
  rcases (undecDerives_single_nonterm (by intro _ h; cases h) w).mp hd with ⟨rhs, hm, hr⟩
  simp only [undecRulesFor_s2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rcases (sld_pairSep_iff false w).mp hr with ⟨B, rfl⟩
    exact ⟨[B], by simp, by simp [encBlocks, List.append_assoc]⟩
  · rcases undecDerives_append_inv [.pOddTop, .term .sep] [.s2] hr with ⟨w₁, w₂, h₁, h₂, rfl⟩
    rcases (sld_pairSep_iff false w₁).mp h₁ with ⟨B, rfl⟩
    have hlt : w₂.length < (((undecEncCfg B).reverse ++ [UndecTermSym.sep] ++
        undecEncCfg (undecCfgStep B)) ++ [UndecTermSym.sep] ++ w₂).length := by simp; omega
    rcases sld_s2_fwd w₂ h₂ with ⟨odds, _, rfl⟩
    exact ⟨B :: odds, by simp, by simp [encBlocks, List.append_assoc]⟩
termination_by w => w.length
private theorem sld_s2_bwd : ∀ (odds : List UndecCfg), odds ≠ [] →
      UndecDerives [.s2] (encBlocks (odds.flatMap fun B =>
        [(undecEncCfg B).reverse, undecEncCfg (undecCfgStep B)]))
  | [], hne => False.elim (hne rfl)
  | [B], _ => by
    simpa [encBlocks, List.append_assoc] using
      undecDerives_single_rule (by simp) ((sld_pairSep_iff false _).mpr ⟨B, rfl⟩)
  | B :: B' :: rest, _ => by
    simpa [encBlocks, List.append_assoc] using undecDerives_single_rule (by simp)
      (undecDerives_append ((sld_pairSep_iff false _).mpr ⟨B, rfl⟩)
        (sld_s2_bwd (B' :: rest) (by simp)))
private theorem history_chain_eq : ∀ (pairs odds : List UndecCfg) (C₀ C_end : UndecCfg),
      (pairs.flatMap fun A => [undecEncCfg A, (undecEncCfg (undecCfgStep A)).reverse]) ++
          [undecEncCfg C_end] =
        undecEncCfg C₀ :: (odds.flatMap fun B =>
          [(undecEncCfg B).reverse, undecEncCfg (undecCfgStep B)]) →
      C_end = undecCfgStep^[2 * pairs.length] C₀
  | [], [], _, _, h => by injection h with h0 _; exact encCfg_inj h0
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by injection h with _ ht; cases ht
  | A :: pairs, B :: odds, C₀, C_end, h => by
    simp only [List.flatMap_cons, List.cons_append] at h
    injection h with hA h1; injection h1 with hB htail
    cases encCfg_inj hA; cases encCfg_inj (List.reverse_injective hB)
    rw [history_chain_eq pairs odds (undecCfgStep (undecCfgStep A)) C_end htail, List.length_cons,
      Nat.mul_succ]
    exact Function.iterate_add_apply undecCfgStep (2 * pairs.length) 2 A
private theorem history_build_eq : ∀ (k : ℕ) (C₀ : UndecCfg),
      (((List.range k).map fun i => undecCfgStep^[2 * i] C₀).flatMap
          fun A => [undecEncCfg A, (undecEncCfg (undecCfgStep A)).reverse]) ++
          [undecEncCfg (undecCfgStep^[2 * k] C₀)] =
        undecEncCfg C₀ :: (((List.range k).map fun i => undecCfgStep^[2 * i + 1] C₀).flatMap
          fun B => [(undecEncCfg B).reverse, undecEncCfg (undecCfgStep B)])
  | 0, _ => rfl
  | k + 1, C₀ => by
    simp only [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton,
      List.flatMap_singleton, List.append_assoc]
    have hs1 : undecCfgStep (undecCfgStep^[2 * k] C₀) = undecCfgStep^[2 * k + 1] C₀ :=
      (Function.iterate_succ_apply' undecCfgStep (2 * k) C₀).symm
    have hs2 : undecCfgStep (undecCfgStep^[2 * k + 1] C₀) = undecCfgStep^[2 * (k + 1)] C₀ :=
      (Function.iterate_succ_apply' undecCfgStep (2 * k + 1) C₀).symm
    rw [← hs2, ← hs1]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      congrArg (· ++ [(undecEncCfg (undecCfgStep (undecCfgStep^[2 * k] C₀))).reverse,
        undecEncCfg (undecCfgStep (undecCfgStep (undecCfgStep^[2 * k] C₀)))])
        (history_build_eq k C₀)
/-- Fixed finite list of classical grammar axiom schemas whose theoremhood problem is
undecidable. -/
noncomputable def undecClassicalAxioms : List (AxiomSchema ℕ) :=
  undecProds.map fun p => .ipa (p.2.map (.fwd ∘ undecEncSym)) (.fwd (undecEncSym p.1))
private def topCF : ClassicalFormula ℕ ℕ := (ClassicalFormula.posAtom 0).or (.negAtom 0)
private def atom1CF : ClassicalFormula ℕ ℕ := .posAtom 1
private def cfConj : List (ClassicalFormula ℕ ℕ) → ClassicalFormula ℕ ℕ
  | [] => topCF | A :: As => A.and (cfConj As)
private noncomputable def symChar (s : UndecSym) : ModalChar ℕ := .fwd (undecEncSym s)
private noncomputable def termChar (t : UndecTermSym) : ModalChar ℕ := symChar (.term t)
private noncomputable def stepAllTermsCF : ClassicalFormula ℕ ℕ :=
  cfConj ((Finset.univ.toList : List UndecTermSym).map fun t => topCF.dia (termChar t))
private noncomputable def serTCF : ClassicalFormula ℕ ℕ :=
  stepAllTermsCF.and (stepAllTermsCF.box (symChar .uUniv))
private noncomputable def uInitWords (e : ℕ) : List UndecTermSym :=
  encBlocks [undecEncCfg (undecInitCfg e)]
/-- Family of classical grammar formulas encoding the halting of the universal Turing machine on
input `e`. -/
noncomputable def undecFormula (e : ℕ) : ClassicalFormula ℕ ℕ :=
  (serTCF.and (atom1CF.box (symChar .s1))).imp
    (ClassicalFormula.diaStr ((uInitWords e).map termChar) (atom1CF.dia (symChar .s2)))
/-- Structural decomposition of `undecFormula` in terms of `incBinaryBits` and fixed syntax
constants. -/
theorem undecFormula_decomp :
    ∃ (A_pre A_post : ClassicalFormula ℕ ℕ) (c_head c_sep c_bit0 c_bit1 : ModalChar ℕ),
      ∀ e : ℕ, undecFormula e = A_pre.imp (ClassicalFormula.diaStr
        (c_head :: ((incBinaryBits^[e] []).reverse.map (fun b => cond b c_bit1 c_bit0) ++
          [c_sep])) A_post) := by
  rcases undecInitCfg_decomp with ⟨h₀, b₀, b₁, hcfg⟩
  refine ⟨serTCF.and (atom1CF.box (symChar .s1)), atom1CF.dia (symChar .s2),
    termChar (.head (some default) h₀), termChar .sep,
    termChar (.cell b₀), termChar (.cell b₁), fun e => ?_⟩
  have hw : (uInitWords e).map termChar = termChar (.head (some default) h₀) ::
        ((incBinaryBits^[e] []).reverse.map
          (fun b => cond b (termChar (.cell b₁)) (termChar (.cell b₀))) ++ [termChar .sep]) := by
    simp only [uInitWords, hcfg e, undecEncCfg_def, List.reverse_nil, List.map_nil,
      List.nil_append, encBlocks, List.map_cons, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.cons_append, List.map_append, List.map_map]
    congr 1; congr 1; apply List.map_congr_left; intro b _; cases b <;> rfl
  rw [← hw]; rfl
private theorem cforces_cfConj {W : Type*} (M : ClassicalModel W ℕ ℕ) (w : W) :
    ∀ (As : List (ClassicalFormula ℕ ℕ)),
      ClassicalForces M w (cfConj As) ↔ ∀ A ∈ As, ClassicalForces M w A
  | [] => by simp [cfConj, topCF, ClassicalForces, Classical.em]
  | A :: As => by
    change ClassicalForces M w A ∧ ClassicalForces M w (cfConj As) ↔ _
    rw [cforces_cfConj M w As, List.forall_mem_cons]
private def wordRelFwd (n : ℕ) (x y : List UndecTermSym) : Prop :=
  ∃ s : UndecSym, undecEncSym s = n ∧ ∃ w : List UndecTermSym, UndecDerives [s] w ∧ y = x ++ w
private def wordModel : ClassicalModel (List UndecTermSym) ℕ ℕ where
  nonempty := ⟨[]⟩
  rel c x y := match c with | .fwd n => wordRelFwd n x y | .bwd n => wordRelFwd n y x
  val y := { p | p = 1 ∧ UndecDerives [.s1] y }
  f3 c _ _ := by cases c <;> rfl
private theorem wordModel_rel_sym (s : UndecSym) (x y : List UndecTermSym) :
    wordModel.rel (symChar s) x y ↔ ∃ w, UndecDerives [s] w ∧ y = x ++ w :=
  ⟨fun ⟨_, hs, w, hw, hy⟩ => undecEncSym_inj hs ▸ ⟨w, hw, hy⟩,
    fun ⟨w, hw, hy⟩ => ⟨s, rfl, w, hw, hy⟩⟩
private theorem wordModel_relStr_syms :
    ∀ (ss : List UndecSym) (x y : List UndecTermSym), wordModel.relStr (ss.map symChar) x y →
      ∃ w, UndecDerives ss w ∧ y = x ++ w
  | [], x, y, h => ⟨[], .nil, by change x = y at h; rw [h, List.append_nil]⟩
  | s :: ss, x, y, h => by
    rcases h with ⟨v, hxv, hvy⟩
    rcases (wordModel_rel_sym s x v).mp hxv with ⟨w₁, hw₁, rfl⟩
    rcases wordModel_relStr_syms ss (x ++ w₁) y hvy with ⟨w₂, hw₂, rfl⟩
    exact ⟨w₁ ++ w₂, by simpa using undecDerives_append hw₁ hw₂, by simp [List.append_assoc]⟩
private theorem wordModel_isExt :
    IsClassicalExtModel {ax | ax ∈ undecClassicalAxioms} wordModel := by
  intro ax hax; change ax ∈ undecClassicalAxioms at hax
  simp only [undecClassicalAxioms, List.mem_map] at hax
  rcases hax with ⟨⟨lhs, rhs⟩, hm, rfl⟩; intro x y hstr
  change wordModel.relStr (rhs.map symChar) x y at hstr
  rcases wordModel_relStr_syms rhs x y hstr with ⟨w, hw, rfl⟩
  exact (wordModel_rel_sym lhs x (x ++ w)).mpr
    ⟨w, undecDerives_single_rule (mem_undecProds_iff.mp hm) hw, rfl⟩
private theorem wordModel_relStr_terms :
    ∀ (ts x y : List UndecTermSym), wordModel.relStr (ts.map termChar) x y ↔ y = x ++ ts
  | [], x, y => by change x = y ↔ y = x ++ []; simp [eq_comm]
  | t :: ts, x, y => by
    refine ⟨fun ⟨v, hxv, hvy⟩ => ?_, fun hy => ⟨x ++ [t], ?_, ?_⟩⟩
    · rcases (wordModel_rel_sym (.term t) x v).mp hxv with ⟨w, hw, rfl⟩
      rw [(undecDerives_terms_only [t] w).mp hw] at hvy
      rw [(wordModel_relStr_terms ts (x ++ [t]) y).mp hvy, List.append_assoc]; rfl
    · exact (wordModel_rel_sym (.term t) x (x ++ [t])).mpr ⟨[t], .term t .nil, rfl⟩
    · rw [wordModel_relStr_terms ts (x ++ [t]) y, hy, List.append_assoc]; rfl
private theorem undecFormula_sound (e : ℕ)
    (h : KmThm {ax | ax ∈ undecClassicalAxioms} (undecFormula e)) :
    ∃ k ≥ 1, (undecCfgStep^[2 * k] (undecInitCfg e)).state = none := by
  have hstep : ∀ x : List UndecTermSym, ClassicalForces wordModel x stepAllTermsCF := fun x =>
    (cforces_cfConj wordModel x _).mpr fun A hA => by
      rcases List.mem_map.mp hA with ⟨t, _, rfl⟩
      exact ⟨x ++ [t], (wordModel_rel_sym (.term t) x (x ++ [t])).mpr ⟨[t], .term t .nil, rfl⟩,
        Classical.em (0 ∈ wordModel.val (x ++ [t]))⟩
  have hser : ClassicalForces wordModel [] serTCF := ⟨hstep [], fun y _ => hstep y⟩
  have hbox : ClassicalForces wordModel [] (atom1CF.box (symChar .s1)) := fun y hy => by
    rcases (wordModel_rel_sym .s1 [] y).mp hy with ⟨w, hw, rfl⟩; exact ⟨rfl, hw⟩
  have hconcl := (classicalForces_imp wordModel [] _ _).mp
    (kmThm_sound h wordModel wordModel_isExt []) ⟨hser, hbox⟩
  rcases (classicalForces_diaStr_iff wordModel [] _ _).mp hconcl with ⟨v, hv, y, hy, hval⟩
  rw [(wordModel_relStr_terms (uInitWords e) [] v).mp hv, List.nil_append] at hy
  rcases (wordModel_rel_sym .s2 (uInitWords e) y).mp hy with ⟨w_tail, hs2, rfl⟩
  rcases sld_s1_fwd _ hval.2 with ⟨pairs, C_end, hpne, hst, heq1⟩
  rcases sld_s2_fwd _ hs2 with ⟨odds, _, rfl⟩
  rw [uInitWords, ← encBlocks_append, List.singleton_append] at heq1
  have hno : ∀ {bs : List (List UndecTermSym)}, (∀ b ∈ bs, ∃ C, b = undecEncCfg C ∨
      b = (undecEncCfg C).reverse) → ∀ b ∈ bs, .sep ∉ b := by
    intro bs hbs b hb; rcases hbs b hb with ⟨C, rfl | rfl⟩ <;> simp [undecEncCfg_def]
  have hch := history_chain_eq pairs odds (undecInitCfg e) C_end
    (encBlocks_inj (hno fun b hb => by
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hb
        rcases hb with ⟨A, _, hA | hA⟩ | hC
        · exact ⟨A, .inl hA⟩
        · exact ⟨_, .inr hA⟩
        · exact ⟨C_end, .inl hC⟩)
      (hno fun b hb => by
        simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hb
        rcases hb with h0 | ⟨B, _, hB | hB⟩
        · exact ⟨_, .inl h0⟩
        · exact ⟨B, .inr hB⟩
        · exact ⟨_, .inl hB⟩) heq1.symm)
  exact ⟨pairs.length, Nat.pos_of_ne_zero (List.length_pos_iff.mpr hpne).ne', hch ▸ hst⟩
private theorem model_ipa_mem {W : Type*} {M : ClassicalModel W ℕ ℕ}
    (hM : IsClassicalExtModel {ax | ax ∈ undecClassicalAxioms} M) {lhs : UndecSym}
    {rhs : List UndecSym} (hm : rhs ∈ undecRulesFor lhs) {x y : W}
    (hr : M.relStr (rhs.map symChar) x y) : M.rel (symChar lhs) x y :=
  hM _ (List.mem_map.mpr ⟨(lhs, rhs), mem_undecProds_iff.mpr hm, rfl⟩) x y hr
private theorem model_relStr_of_sld {W : Type*} {M : ClassicalModel W ℕ ℕ}
    (hM : IsClassicalExtModel {ax | ax ∈ undecClassicalAxioms} M) :
    ∀ {ss : List UndecSym} {w : List UndecTermSym} {x y : W},
      UndecDerives ss w → M.relStr (w.map termChar) x y → M.relStr (ss.map symChar) x y
  | _, _, _, _, .nil, hr => hr
  | _, _, x, y, .term _ hs, hr => by
    rcases hr with ⟨v, hxv, hvy⟩; exact ⟨v, hxv, model_relStr_of_sld hM hs hvy⟩
  | _, _, x, y, @UndecDerives.rule _ _ _ w₁ w₂ hm h₁ h₂, hr => by
    rw [List.map_append] at hr
    rcases (M.relStr_append (w₁.map termChar) (w₂.map termChar) x y).mp hr with ⟨z, hxz, hzy⟩
    exact ⟨z, model_ipa_mem hM hm (model_relStr_of_sld hM h₁ hxz), model_relStr_of_sld hM h₂ hzy⟩
private theorem model_exists_term_path {W : Type*} {M : ClassicalModel W ℕ ℕ}
    (hM : IsClassicalExtModel {ax | ax ∈ undecClassicalAxioms} M) {v₀ : W}
    (hser : ClassicalForces M v₀ serTCF) :
    ∀ (ts : List UndecTermSym), ts ≠ [] →
      ∃ v, M.relStr (ts.map termChar) v₀ v ∧ M.rel (symChar .uUniv) v₀ v := by
  have hstepAt : ∀ {u : W}, ClassicalForces M u stepAllTermsCF → ∀ t : UndecTermSym,
      ∃ u', M.rel (termChar t) u u' := fun hst t => by
    rcases (cforces_cfConj M _ _).mp hst _ (List.mem_map.mpr
      ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩) with ⟨u', hu', _⟩; exact ⟨u', hu'⟩
  obtain ⟨h0, hbox⟩ := hser
  intro ts; induction ts using List.reverseRecOn with
  | nil => intro hne; exact False.elim (hne rfl)
  | append_singleton init t ih =>
    intro _; rcases init with _ | ⟨t₀, rest⟩
    · rcases hstepAt h0 t with ⟨v₁, hv₁⟩
      exact ⟨v₁, ⟨v₁, hv₁, rfl⟩, model_ipa_mem hM (undecRulesFor_term_mem t) ⟨v₁, hv₁, rfl⟩⟩
    · rcases ih (by simp) with ⟨v₁, hstr₁, hu₁⟩
      rcases hstepAt (hbox v₁ hu₁) t with ⟨v₂, hv₂⟩
      have hu₂ := model_ipa_mem hM (undecRulesFor_term_mem t) ⟨v₂, hv₂, rfl⟩
      have hu12 := model_ipa_mem hM undecRulesFor_uUniv_pair ⟨v₁, hu₁, ⟨v₂, hu₂, rfl⟩⟩
      rw [List.map_append]
      exact ⟨v₂, (M.relStr_append _ _ v₀ v₂).mpr ⟨v₁, hstr₁, ⟨v₂, hv₂, rfl⟩⟩, hu12⟩
private theorem undecFormula_complete (e : ℕ)
    (h : ∃ k ≥ 1, (undecCfgStep^[2 * k] (undecInitCfg e)).state = none) :
    KmThm {ax | ax ∈ undecClassicalAxioms} (undecFormula e) := by
  refine kmThm_of_classicalValid fun W M hM v₀ => ?_
  rw [undecFormula, classicalForces_imp]; rintro ⟨hser, hboxS1⟩
  rcases h with ⟨k, hk, hst⟩
  let C₀ := undecInitCfg e
  let pairs := (List.range k).map fun i => undecCfgStep^[2 * i] C₀
  let odds := (List.range k).map fun i => undecCfgStep^[2 * i + 1] C₀
  let w_tail := encBlocks (odds.flatMap fun B =>
    [(undecEncCfg B).reverse, undecEncCfg (undecCfgStep B)])
  have hfull_ne : uInitWords e ++ w_tail ≠ [] := by simp [uInitWords, encBlocks]
  rcases model_exists_term_path hM hser (uInitWords e ++ w_tail) hfull_ne with ⟨v_end, hstr, _⟩
  rw [List.map_append] at hstr
  rcases (M.relStr_append _ _ v₀ v_end).mp hstr with ⟨v_mid, hinit, htail⟩
  have hpne : pairs ≠ [] := List.ne_nil_of_length_pos (by simp [pairs]; omega)
  have hone : odds ≠ [] := List.ne_nil_of_length_pos (by simp [odds]; omega)
  have hs1_eq : uInitWords e ++ w_tail = encBlocks ((pairs.flatMap fun A =>
        [undecEncCfg A, (undecEncCfg (undecCfgStep A)).reverse]) ++
        [undecEncCfg (undecCfgStep^[2 * k] C₀)]) := by
    rw [uInitWords, ← encBlocks_append, List.singleton_append, ← history_build_eq k C₀]
  have hs1 : M.relStr ([symChar .s1]) v₀ v_end := by
    have hpath : M.relStr ((uInitWords e ++ w_tail).map termChar) v₀ v_end := by
      rw [List.map_append]; exact (M.relStr_append _ _ v₀ v_end).mpr ⟨v_mid, hinit, htail⟩
    rw [hs1_eq] at hpath
    exact model_relStr_of_sld hM (sld_s1_bwd pairs (undecCfgStep^[2 * k] C₀) hpne hst) hpath
  have hs2 := model_relStr_of_sld hM (sld_s2_bwd odds hone) htail
  rcases hs1 with ⟨z₁, hrS1, hzv⟩; cases hzv
  rcases hs2 with ⟨z₂, hrS2, hzv⟩; cases hzv
  exact (classicalForces_diaStr_iff M v₀ _ _).mpr ⟨v_mid, hinit, v_end, hrS2, hboxS1 v_end hrS1⟩
/-- Theoremhood of `undecFormula e` in the fixed finite classical grammar logic
`undecClassicalAxioms` is undecidable over `e : ℕ`. -/
theorem undecFormula_kmThm_undecidable :
    ¬ ComputablePred (fun e : ℕ => KmThm {ax | ax ∈ undecClassicalAxioms} (undecFormula e)) :=
  fun h => undec_even_cfgStep_undecidable
    (h.of_eq fun e => ⟨undecFormula_sound e, undecFormula_complete e⟩)

end WordModelReduction

/-! ### Gödel Coding (`Primcodable`) of Grammar Logic Syntax -/

section SyntaxCoding
/-- Primitive recursive Gödel coding of modal characters $\Sigma = \Sigma^+ \cup \Sigma^-$. -/
instance instPrimcodableModalChar {α : Type*} [Primcodable α] : Primcodable (ModalChar α) :=
  Primcodable.ofEquiv (α ⊕ α)
    { toFun := fun | .fwd a => .inl a | .bwd a => .inr a
      invFun := fun | .inl a => .fwd a | .inr a => .bwd a
      left_inv := fun x => by cases x <;> rfl, right_inv := fun s => by cases s <;> rfl }
/-- Primitive recursive Gödel coding of grammar-logic extension axiom schemas. -/
instance instPrimcodableAxiomSchema {α : Type*} [Primcodable α] : Primcodable (AxiomSchema α) :=
  Primcodable.ofEquiv (ModalChar α ⊕ (List (ModalChar α) × ModalChar α))
    { toFun := fun | .ser x => .inl x | .ipa s x => .inr (s, x)
      invFun := fun | .inl x => .ser x | .inr (s, x) => .ipa s x
      left_inv := fun ax => by cases ax <;> rfl
      right_inv := fun s => by rcases s with x | ⟨s, x⟩ <;> rfl }
/-- Canonical Gödel code for a classical NNF formula. -/
def cfCode {P α : Type*} [Primcodable P] [Primcodable α] : ClassicalFormula P α → ℕ
  | .posAtom p => 6 * Encodable.encode p
  | .negAtom p => 6 * Encodable.encode p + 1
  | .dia x A => 6 * Nat.pair (Encodable.encode x) (cfCode A) + 2
  | .box x A => 6 * Nat.pair (Encodable.encode x) (cfCode A) + 3
  | .or A B => 6 * Nat.pair (cfCode A) (cfCode B) + 4
  | .and A B => 6 * Nat.pair (cfCode A) (cfCode B) + 5
private theorem pair_l_lt_of_div {n : ℕ} (hn : 0 < n) : (n / 6).unpair.1 < n := by
  have := Nat.left_le_pair (n / 6).unpair.1 (n / 6).unpair.2
  rw [Nat.pair_unpair] at this; omega
private theorem pair_r_lt_of_div {n : ℕ} (hn : 0 < n) : (n / 6).unpair.2 < n := by
  have := Nat.right_le_pair (n / 6).unpair.1 (n / 6).unpair.2
  rw [Nat.pair_unpair] at this; omega
/-- Canonical Gödel decoder for classical NNF formulas. -/
def cfUncode {P α : Type*} [Primcodable P] [Primcodable α] (n : ℕ) :
    Option (ClassicalFormula P α) :=
  let q := n / 6
  if h0 : n % 6 = 0 then (Encodable.decode q).map .posAtom
  else if h1 : n % 6 = 1 then (Encodable.decode q).map .negAtom
  else if h2 : n % 6 = 2 then
    have : q.unpair.2 < n := pair_r_lt_of_div (by omega)
    (Encodable.decode q.unpair.1).bind fun x => (cfUncode q.unpair.2).map (.dia x)
  else if h3 : n % 6 = 3 then
    have : q.unpair.2 < n := pair_r_lt_of_div (by omega)
    (Encodable.decode q.unpair.1).bind fun x => (cfUncode q.unpair.2).map (.box x)
  else if h4 : n % 6 = 4 then
    have : q.unpair.1 < n := pair_l_lt_of_div (by omega)
    have : q.unpair.2 < n := pair_r_lt_of_div (by omega)
    (cfUncode q.unpair.1).bind fun A => (cfUncode q.unpair.2).map (.or A)
  else
    have : q.unpair.1 < n := pair_l_lt_of_div (by omega)
    have : q.unpair.2 < n := pair_r_lt_of_div (by omega)
    (cfUncode q.unpair.1).bind fun A => (cfUncode q.unpair.2).map (.and A)
/-- Decoding the Gödel code of a classical NNF formula recovers the original formula. -/
theorem cfUncode_cfCode {P α : Type*} [Primcodable P] [Primcodable α] :
    ∀ A : ClassicalFormula P α, cfUncode (cfCode A) = some A
  | .posAtom p => by rw [cfUncode]; simp [cfCode]
  | .negAtom p => by
    rw [cfUncode]
    have hm : (6 * Encodable.encode p + 1) % 6 = 1 := by omega
    have hq : (6 * Encodable.encode p + 1) / 6 = Encodable.encode p := by omega
    simp [cfCode, hm, hq]
  | .dia x A => by
    rw [cfUncode]
    have hm : (6 * Nat.pair (Encodable.encode x) (cfCode A) + 2) % 6 = 2 := by omega
    have hq : (6 * Nat.pair (Encodable.encode x) (cfCode A) + 2) / 6 =
        Nat.pair (Encodable.encode x) (cfCode A) := by omega
    simp [cfCode, hm, hq, cfUncode_cfCode A]
  | .box x A => by
    rw [cfUncode]
    have hm : (6 * Nat.pair (Encodable.encode x) (cfCode A) + 3) % 6 = 3 := by omega
    have hq : (6 * Nat.pair (Encodable.encode x) (cfCode A) + 3) / 6 =
        Nat.pair (Encodable.encode x) (cfCode A) := by omega
    simp [cfCode, hm, hq, cfUncode_cfCode A]
  | .or A B => by
    rw [cfUncode]
    have hm : (6 * Nat.pair (cfCode A) (cfCode B) + 4) % 6 = 4 := by omega
    have hq : (6 * Nat.pair (cfCode A) (cfCode B) + 4) / 6 = Nat.pair (cfCode A) (cfCode B) := by
      omega
    simp [cfCode, hm, hq, cfUncode_cfCode A, cfUncode_cfCode B]
  | .and A B => by
    rw [cfUncode]
    have hm : (6 * Nat.pair (cfCode A) (cfCode B) + 5) % 6 = 5 := by omega
    have hq : (6 * Nat.pair (cfCode A) (cfCode B) + 5) / 6 = Nat.pair (cfCode A) (cfCode B) := by
      omega
    simp [cfCode, hm, hq, cfUncode_cfCode A, cfUncode_cfCode B]
private theorem primrec_optSucc {β γ : Type*} [Primcodable β] [Primcodable γ] {f : β → Option γ}
    (hf : Primrec f) {h : β → γ → ℕ} (hh : Primrec₂ h) :
    Primrec fun b => Option.casesOn (motive := fun _ => ℕ) (f b) 0 fun c => h b c + 1 :=
  Primrec.option_casesOn hf (Primrec.const 0)
    (Primrec.nat_add.comp hh (Primrec.const 1)).to₂
private theorem primrec_getEncPred {β : Type*} [Primcodable β] {l : β → List ℕ} (hl : Primrec l)
    {h : β → ℕ → ℕ} (hh : Primrec₂ h) {k : β → ℕ} (hk : Primrec k) :
    Primrec fun b : β =>
      Option.casesOn (motive := fun _ => ℕ) ((l b)[k b]?) 0 fun e =>
        if e = 0 then 0 else h b (e - 1) :=
  Primrec.option_casesOn (Primrec.list_getElem?.comp hl hk) (Primrec.const 0)
    ((Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (hh.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))) :
        Primrec fun p : β × ℕ => if p.2 = 0 then 0 else h p.1 (p.2 - 1)).to₂
private theorem primrec_natPair : Primrec₂ Nat.pair := Primrec.encode
private def cfEncStepFun (P α : Type*) [Primcodable P] [Primcodable α] (hist : List ℕ) : ℕ :=
  let n := hist.length
  let q := n / 6
  if n % 6 = 0 then
    Option.casesOn (Encodable.decode (α := P) q) 0 fun p => 6 * Encodable.encode p + 1
  else if n % 6 = 1 then
    Option.casesOn (Encodable.decode (α := P) q) 0 fun p => (6 * Encodable.encode p + 1) + 1
  else if n % 6 = 2 then
    Option.casesOn (Encodable.decode (α := ModalChar α) q.unpair.1) 0 fun x =>
      Option.casesOn hist[q.unpair.2]? 0 fun e =>
        if e = 0 then 0 else (6 * Nat.pair (Encodable.encode x) (e - 1) + 2) + 1
  else if n % 6 = 3 then
    Option.casesOn (Encodable.decode (α := ModalChar α) q.unpair.1) 0 fun x =>
      Option.casesOn hist[q.unpair.2]? 0 fun e =>
        if e = 0 then 0 else (6 * Nat.pair (Encodable.encode x) (e - 1) + 3) + 1
  else if n % 6 = 4 then
    Option.casesOn hist[q.unpair.1]? 0 fun e₁ =>
      if e₁ = 0 then 0 else Option.casesOn hist[q.unpair.2]? 0 fun e₂ =>
        if e₂ = 0 then 0 else (6 * Nat.pair (e₁ - 1) (e₂ - 1) + 4) + 1
  else
    Option.casesOn hist[q.unpair.1]? 0 fun e₁ =>
      if e₁ = 0 then 0 else Option.casesOn hist[q.unpair.2]? 0 fun e₂ =>
        if e₂ = 0 then 0 else (6 * Nat.pair (e₁ - 1) (e₂ - 1) + 5) + 1
private theorem primrec_cfEncStepFun (P α : Type*) [Primcodable P] [Primcodable α] :
    Primrec (cfEncStepFun P α) := by
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hq : Primrec (fun l : List ℕ => l.length / 6) := Primrec.nat_div.comp hlen (Primrec.const 6)
  have hr : Primrec (fun l : List ℕ => l.length % 6) := Primrec.nat_mod.comp hlen (Primrec.const 6)
  have hq1 : Primrec (fun l : List ℕ => (l.length / 6).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun l : List ℕ => (l.length / 6).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hb0 : Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := P) (l.length / 6)) 0 fun p =>
        6 * Encodable.encode p + 1) :=
    primrec_optSucc (Primrec.decode.comp hq)
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec.encode.comp Primrec.snd)).to₂
  have hb1 : Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := P) (l.length / 6)) 0 fun p =>
        (6 * Encodable.encode p + 1) + 1) :=
    primrec_optSucc (Primrec.decode.comp hq)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 6) (Primrec.encode.comp Primrec.snd))
        (Primrec.const 1)).to₂
  have hmodal : ∀ k : ℕ, Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ)
        (Encodable.decode (α := ModalChar α) (l.length / 6).unpair.1) 0 fun x =>
          Option.casesOn (motive := fun _ => ℕ) l[(l.length / 6).unpair.2]? 0 fun e =>
            if e = 0 then 0 else (6 * Nat.pair (Encodable.encode x) (e - 1) + k) + 1) := fun k =>
    Primrec.option_casesOn (Primrec.decode.comp hq1) (Primrec.const 0)
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp Primrec.fst (hq2.comp Primrec.fst)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
          (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
            (primrec_natPair.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))) (Primrec.const k))
            (Primrec.const 1))).to₂).to₂
  have hbin : ∀ k : ℕ, Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ) l[(l.length / 6).unpair.1]? 0 fun e₁ =>
        if e₁ = 0 then 0 else
          Option.casesOn (motive := fun _ => ℕ) l[(l.length / 6).unpair.2]? 0 fun e₂ =>
            if e₂ = 0 then 0 else (6 * Nat.pair (e₁ - 1) (e₂ - 1) + k) + 1) := fun k =>
    primrec_getEncPred Primrec.id
      (primrec_getEncPred Primrec.fst
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
          (primrec_natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
          (Primrec.const k)) (Primrec.const 1)).to₂
        (hq2.comp Primrec.fst)).to₂ hq1
  refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hb0
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hb1
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (hmodal 2)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (hmodal 3)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) (hbin 4) (hbin 5)))))
private theorem cfEncStepFun_spec (P α : Type*) [Primcodable P] [Primcodable α] (n : ℕ) :
    let : Encodable (ClassicalFormula P α) := ⟨cfCode, cfUncode, cfUncode_cfCode⟩
    cfEncStepFun P α (List.map (fun m => Encodable.encode (cfUncode (P := P) (α := α) m))
      (List.range n)) = Encodable.encode (cfUncode (P := P) (α := α) n) := by
  let : Encodable (ClassicalFormula P α) := ⟨cfCode, cfUncode, cfUncode_cfCode⟩
  unfold cfEncStepFun; simp only [List.length_map, List.length_range]
  rw [cfUncode]
  split_ifs with h0 h1 h2 h3 h4
  · cases Encodable.decode (α := P) (n / 6) <;> simp [cfCode]
  · cases Encodable.decode (α := P) (n / 6) <;> simp [cfCode]
  · have hlt := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some]
    cases Encodable.decode (α := ModalChar α) (n / 6).unpair.1
    · simp
    · cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cfCode]
  · have hlt := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some]
    cases Encodable.decode (α := ModalChar α) (n / 6).unpair.1
    · simp
    · cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cfCode]
  · have hlt1 := pair_l_lt_of_div (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some]
    cases cfUncode (P := P) (α := α) (n / 6).unpair.1
    · simp
    · cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cfCode]
  · have hlt1 := pair_l_lt_of_div (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some]
    cases cfUncode (P := P) (α := α) (n / 6).unpair.1
    · simp
    · cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cfCode]

/-- Primitive recursive Gödel coding of classical formulas $\mathcal{L}^\mathrm{C}(\Sigma)$. -/
instance instPrimcodableClassicalFormula {P α : Type*} [Primcodable P] [Primcodable α] :
    Primcodable (ClassicalFormula P α) :=
  @Primcodable.mk (ClassicalFormula P α) ⟨cfCode, cfUncode, cfUncode_cfCode⟩ <| by
    let : Encodable (ClassicalFormula P α) := ⟨cfCode, cfUncode, cfUncode_cfCode⟩
    refine Primrec.nat_iff.mp <| (Primrec.nat_strong_rec
      (fun _ n => Encodable.encode (cfUncode (P := P) (α := α) n))
      (g := fun _ hist => some (cfEncStepFun P α hist))
      (Primrec.option_some.comp ((primrec_cfEncStepFun P α).comp Primrec.snd))
      fun _ n => by simp [cfEncStepFun_spec P α n]).comp (Primrec.const ()) Primrec.id
private theorem primrec_cf_dia {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec₂ (ClassicalFormula.dia : ModalChar α → ClassicalFormula P α → ClassicalFormula P α) :=
  Primrec₂.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (primrec_natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 2)).to₂
private theorem primrec_cf_or {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec₂ (ClassicalFormula.or :
      ClassicalFormula P α → ClassicalFormula P α → ClassicalFormula P α) :=
  Primrec₂.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (primrec_natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 4)).to₂

/-- Canonical Gödel code for an intuitionistic grammar-logic formula. -/
def fCode {P α : Type*} [Primcodable P] [Primcodable α] : Formula P α → ℕ
  | .atom p => 7 * Encodable.encode p
  | .bot => 1
  | .or A B => 7 * Nat.pair (fCode A) (fCode B) + 2
  | .and A B => 7 * Nat.pair (fCode A) (fCode B) + 3
  | .imp A B => 7 * Nat.pair (fCode A) (fCode B) + 4
  | .dia x A => 7 * Nat.pair (Encodable.encode x) (fCode A) + 5
  | .box x A => 7 * Nat.pair (Encodable.encode x) (fCode A) + 6
private theorem pair_l_lt_of_div7 {n : ℕ} (hn : 2 ≤ n) : (n / 7).unpair.1 < n := by
  have := Nat.left_le_pair (n / 7).unpair.1 (n / 7).unpair.2
  rw [Nat.pair_unpair] at this; omega
private theorem pair_r_lt_of_div7 {n : ℕ} (hn : 2 ≤ n) : (n / 7).unpair.2 < n := by
  have := Nat.right_le_pair (n / 7).unpair.1 (n / 7).unpair.2
  rw [Nat.pair_unpair] at this; omega
/-- Canonical Gödel decoder for intuitionistic grammar-logic formulas. -/
def fUncode {P α : Type*} [Primcodable P] [Primcodable α] (n : ℕ) :
    Option (Formula P α) :=
  let q := n / 7
  if h0 : n % 7 = 0 then (Encodable.decode q).map .atom
  else if h1 : n % 7 = 1 then if n = 1 then some .bot else none
  else if h2 : n % 7 = 2 then
    have : q.unpair.1 < n := pair_l_lt_of_div7 (by omega)
    have : q.unpair.2 < n := pair_r_lt_of_div7 (by omega)
    (fUncode q.unpair.1).bind fun A => (fUncode q.unpair.2).map (.or A)
  else if h3 : n % 7 = 3 then
    have : q.unpair.1 < n := pair_l_lt_of_div7 (by omega)
    have : q.unpair.2 < n := pair_r_lt_of_div7 (by omega)
    (fUncode q.unpair.1).bind fun A => (fUncode q.unpair.2).map (.and A)
  else if h4 : n % 7 = 4 then
    have : q.unpair.1 < n := pair_l_lt_of_div7 (by omega)
    have : q.unpair.2 < n := pair_r_lt_of_div7 (by omega)
    (fUncode q.unpair.1).bind fun A => (fUncode q.unpair.2).map (.imp A)
  else if h5 : n % 7 = 5 then
    have : q.unpair.2 < n := pair_r_lt_of_div7 (by omega)
    (Encodable.decode q.unpair.1).bind fun x => (fUncode q.unpair.2).map (.dia x)
  else
    have : q.unpair.2 < n := pair_r_lt_of_div7 (by omega)
    (Encodable.decode q.unpair.1).bind fun x => (fUncode q.unpair.2).map (.box x)
/-- Decoding the Gödel code of an intuitionistic formula recovers the original formula. -/
theorem fUncode_fCode {P α : Type*} [Primcodable P] [Primcodable α] :
    ∀ A : Formula P α, fUncode (fCode A) = some A
  | .atom p => by rw [fUncode]; simp [fCode]
  | .bot => by rw [fUncode]; simp [fCode]
  | .or A B => by
    rw [fUncode]
    have hm : (7 * Nat.pair (fCode A) (fCode B) + 2) % 7 = 2 := by omega
    have hq : (7 * Nat.pair (fCode A) (fCode B) + 2) / 7 = Nat.pair (fCode A) (fCode B) := by
      omega
    simp [fCode, hm, hq, fUncode_fCode A, fUncode_fCode B]
  | .and A B => by
    rw [fUncode]
    have hm : (7 * Nat.pair (fCode A) (fCode B) + 3) % 7 = 3 := by omega
    have hq : (7 * Nat.pair (fCode A) (fCode B) + 3) / 7 = Nat.pair (fCode A) (fCode B) := by
      omega
    simp [fCode, hm, hq, fUncode_fCode A, fUncode_fCode B]
  | .imp A B => by
    rw [fUncode]
    have hm : (7 * Nat.pair (fCode A) (fCode B) + 4) % 7 = 4 := by omega
    have hq : (7 * Nat.pair (fCode A) (fCode B) + 4) / 7 = Nat.pair (fCode A) (fCode B) := by
      omega
    simp [fCode, hm, hq, fUncode_fCode A, fUncode_fCode B]
  | .dia x A => by
    rw [fUncode]
    have hm : (7 * Nat.pair (Encodable.encode x) (fCode A) + 5) % 7 = 5 := by omega
    have hq : (7 * Nat.pair (Encodable.encode x) (fCode A) + 5) / 7 =
        Nat.pair (Encodable.encode x) (fCode A) := by omega
    simp [fCode, hm, hq, fUncode_fCode A]
  | .box x A => by
    rw [fUncode]
    have hm : (7 * Nat.pair (Encodable.encode x) (fCode A) + 6) % 7 = 6 := by omega
    have hq : (7 * Nat.pair (Encodable.encode x) (fCode A) + 6) / 7 =
        Nat.pair (Encodable.encode x) (fCode A) := by omega
    simp [fCode, hm, hq, fUncode_fCode A]
private def fEncStepFun (P α : Type*) [Primcodable P] [Primcodable α] (hist : List ℕ) : ℕ :=
  let n := hist.length
  let q := n / 7
  if n % 7 = 0 then
    Option.casesOn (Encodable.decode (α := P) q) 0 fun p => 7 * Encodable.encode p + 1
  else if n % 7 = 1 then if n = 1 then 2 else 0
  else if n % 7 = 2 then
    Option.casesOn hist[q.unpair.1]? 0 fun e₁ =>
      if e₁ = 0 then 0 else Option.casesOn hist[q.unpair.2]? 0 fun e₂ =>
        if e₂ = 0 then 0 else (7 * Nat.pair (e₁ - 1) (e₂ - 1) + 2) + 1
  else if n % 7 = 3 then
    Option.casesOn hist[q.unpair.1]? 0 fun e₁ =>
      if e₁ = 0 then 0 else Option.casesOn hist[q.unpair.2]? 0 fun e₂ =>
        if e₂ = 0 then 0 else (7 * Nat.pair (e₁ - 1) (e₂ - 1) + 3) + 1
  else if n % 7 = 4 then
    Option.casesOn hist[q.unpair.1]? 0 fun e₁ =>
      if e₁ = 0 then 0 else Option.casesOn hist[q.unpair.2]? 0 fun e₂ =>
        if e₂ = 0 then 0 else (7 * Nat.pair (e₁ - 1) (e₂ - 1) + 4) + 1
  else if n % 7 = 5 then
    Option.casesOn (Encodable.decode (α := ModalChar α) q.unpair.1) 0 fun x =>
      Option.casesOn hist[q.unpair.2]? 0 fun e =>
        if e = 0 then 0 else (7 * Nat.pair (Encodable.encode x) (e - 1) + 5) + 1
  else
    Option.casesOn (Encodable.decode (α := ModalChar α) q.unpair.1) 0 fun x =>
      Option.casesOn hist[q.unpair.2]? 0 fun e =>
        if e = 0 then 0 else (7 * Nat.pair (Encodable.encode x) (e - 1) + 6) + 1
private theorem primrec_fEncStepFun (P α : Type*) [Primcodable P] [Primcodable α] :
    Primrec (fEncStepFun P α) := by
  have hlen : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hq : Primrec (fun l : List ℕ => l.length / 7) := Primrec.nat_div.comp hlen (Primrec.const 7)
  have hr : Primrec (fun l : List ℕ => l.length % 7) := Primrec.nat_mod.comp hlen (Primrec.const 7)
  have hq1 : Primrec (fun l : List ℕ => (l.length / 7).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun l : List ℕ => (l.length / 7).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hb0 : Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := P) (l.length / 7)) 0 fun p =>
        7 * Encodable.encode p + 1) :=
    primrec_optSucc (Primrec.decode.comp hq)
      (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.encode.comp Primrec.snd)).to₂
  have hb1 : Primrec (fun l : List ℕ => if l.length = 1 then 2 else 0) :=
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const 2) (Primrec.const 0)
  have hbin : ∀ k : ℕ, Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ) l[(l.length / 7).unpair.1]? 0 fun e₁ =>
        if e₁ = 0 then 0 else
          Option.casesOn (motive := fun _ => ℕ) l[(l.length / 7).unpair.2]? 0 fun e₂ =>
            if e₂ = 0 then 0 else (7 * Nat.pair (e₁ - 1) (e₂ - 1) + k) + 1) := fun k =>
    primrec_getEncPred Primrec.id
      (primrec_getEncPred Primrec.fst
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7)
          (primrec_natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
          (Primrec.const k)) (Primrec.const 1)).to₂
        (hq2.comp Primrec.fst)).to₂ hq1
  have hmodal : ∀ k : ℕ, Primrec (fun l : List ℕ =>
      Option.casesOn (motive := fun _ => ℕ)
        (Encodable.decode (α := ModalChar α) (l.length / 7).unpair.1) 0 fun x =>
          Option.casesOn (motive := fun _ => ℕ) l[(l.length / 7).unpair.2]? 0 fun e =>
            if e = 0 then 0 else (7 * Nat.pair (Encodable.encode x) (e - 1) + k) + 1) := fun k =>
    Primrec.option_casesOn (Primrec.decode.comp hq1) (Primrec.const 0)
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp Primrec.fst (hq2.comp Primrec.fst)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
          (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7)
            (primrec_natPair.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))) (Primrec.const k))
            (Primrec.const 1))).to₂).to₂
  refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hb0
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hb1
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (hbin 2)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (hbin 3)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) (hbin 4)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 5)) (hmodal 5) (hmodal 6))))))
private theorem fEncStepFun_spec (P α : Type*) [Primcodable P] [Primcodable α] (n : ℕ) :
    let : Encodable (Formula P α) := ⟨fCode, fUncode, fUncode_fCode⟩
    fEncStepFun P α (List.map (fun m => Encodable.encode (fUncode (P := P) (α := α) m))
      (List.range n)) = Encodable.encode (fUncode (P := P) (α := α) n) := by
  let : Encodable (Formula P α) := ⟨fCode, fUncode, fUncode_fCode⟩
  unfold fEncStepFun; simp only [List.length_map, List.length_range]; rw [fUncode]
  split_ifs with h0 h1 hn1 h2 h3 h4 h5
  · cases Encodable.decode (α := P) (n / 7) <;> simp [fCode]
  · simp [fCode]
  · rfl
  · have hlt1 := pair_l_lt_of_div7 (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div7 (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some]
    cases fUncode (P := P) (α := α) (n / 7).unpair.1
    · simp
    · cases fUncode (P := P) (α := α) (n / 7).unpair.2 <;> simp [fCode]
  · have hlt1 := pair_l_lt_of_div7 (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div7 (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some]
    cases fUncode (P := P) (α := α) (n / 7).unpair.1
    · simp
    · cases fUncode (P := P) (α := α) (n / 7).unpair.2 <;> simp [fCode]
  · have hlt1 := pair_l_lt_of_div7 (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div7 (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some]
    cases fUncode (P := P) (α := α) (n / 7).unpair.1
    · simp
    · cases fUncode (P := P) (α := α) (n / 7).unpair.2 <;> simp [fCode]
  · have hlt := pair_r_lt_of_div7 (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some]
    cases Encodable.decode (α := ModalChar α) (n / 7).unpair.1
    · simp
    · cases fUncode (P := P) (α := α) (n / 7).unpair.2 <;> simp [fCode]
  · have hlt := pair_r_lt_of_div7 (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some]
    cases Encodable.decode (α := ModalChar α) (n / 7).unpair.1
    · simp
    · cases fUncode (P := P) (α := α) (n / 7).unpair.2 <;> simp [fCode]

/-- Primitive recursive Gödel coding of intuitionistic formulas $\mathcal{L}(\Sigma)$. -/
instance instPrimcodableFormula {P α : Type*} [Primcodable P] [Primcodable α] :
    Primcodable (Formula P α) :=
  @Primcodable.mk (Formula P α) ⟨fCode, fUncode, fUncode_fCode⟩ <| by
    let : Encodable (Formula P α) := ⟨fCode, fUncode, fUncode_fCode⟩
    refine Primrec.nat_iff.mp <| (Primrec.nat_strong_rec
      (fun _ n => Encodable.encode (fUncode (P := P) (α := α) n))
      (g := fun _ hist => some (fEncStepFun P α hist))
      (Primrec.option_some.comp ((primrec_fEncStepFun P α).comp Primrec.snd))
      fun _ n => by simp [fEncStepFun_spec P α n]).comp (Primrec.const ()) Primrec.id
private theorem primrec_f_and {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec₂ (Formula.and : Formula P α → Formula P α → Formula P α) :=
  Primrec₂.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7)
    (primrec_natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 3)).to₂
private theorem primrec_f_imp {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec₂ (Formula.imp : Formula P α → Formula P α → Formula P α) :=
  Primrec₂.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7)
    (primrec_natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 4)).to₂
private theorem primrec_f_box {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec₂ (Formula.box : ModalChar α → Formula P α → Formula P α) :=
  Primrec₂.encode_iff.mp <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7)
    (primrec_natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 6)).to₂
private theorem primrec_f_atom {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec (Formula.atom : P → Formula P α) :=
  Primrec.encode_iff.mp <| Primrec.nat_mul.comp (Primrec.const 7) Primrec.encode
private theorem primrec_f_neg {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec (Formula.neg : Formula P α → Formula P α) :=
  primrec_f_imp.comp Primrec.id (Primrec.const (Formula.bot : Formula P α))
private def ddnStepFun (P α : Type*) [Primcodable P] [Primcodable α]
    (hist : List (Option (Formula P α))) : Option (Formula P α) :=
  let n := hist.length
  let q := n / 6
  if n % 6 = 0 then (Encodable.decode (α := P) q).map fun p => (Formula.atom p).neg.neg
  else if n % 6 = 1 then (Encodable.decode (α := P) q).map fun p => (Formula.atom p).neg.neg.neg
  else if n % 6 = 2 then
    (Encodable.decode (α := ModalChar α) q.unpair.1).bind fun x =>
      hist[q.unpair.2]?.join.map fun F => (F.neg.box x).neg
  else if n % 6 = 3 then
    (Encodable.decode (α := ModalChar α) q.unpair.1).bind fun x =>
      hist[q.unpair.2]?.join.map fun F => F.box x
  else if n % 6 = 4 then
    hist[q.unpair.1]?.join.bind fun F₁ =>
      hist[q.unpair.2]?.join.map fun F₂ => (F₁.neg.and F₂.neg).neg
  else
    hist[q.unpair.1]?.join.bind fun F₁ =>
      hist[q.unpair.2]?.join.map fun F₂ => F₁.and F₂
private theorem primrec_ddnStepFun (P α : Type*) [Primcodable P] [Primcodable α] :
    Primrec (ddnStepFun P α) := by
  have hlen : Primrec (List.length : List (Option (Formula P α)) → ℕ) := Primrec.list_length
  have hq : Primrec (fun l : List (Option (Formula P α)) => l.length / 6) :=
    Primrec.nat_div.comp hlen (Primrec.const 6)
  have hr : Primrec (fun l : List (Option (Formula P α)) => l.length % 6) :=
    Primrec.nat_mod.comp hlen (Primrec.const 6)
  have hq1 : Primrec (fun l : List (Option (Formula P α)) => (l.length / 6).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun l : List (Option (Formula P α)) => (l.length / 6).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hjoin : ∀ {k : List (Option (Formula P α)) → ℕ}, Primrec k →
      Primrec fun l => l[k l]?.join := fun hk =>
    Primrec.option_bind (Primrec.list_getElem?.comp Primrec.id hk) Primrec.snd.to₂
  have hn : Primrec (fun p : P => (Formula.atom p).neg.neg (α := α)) :=
    primrec_f_neg.comp (primrec_f_neg.comp primrec_f_atom)
  have hb0 := Primrec.option_map (Primrec.decode.comp hq) (hn.comp Primrec.snd).to₂
  have hb1 := Primrec.option_map (Primrec.decode.comp hq)
    ((primrec_f_neg.comp hn).comp Primrec.snd).to₂
  have hb2 := Primrec.option_bind (Primrec.decode.comp hq1)
    (Primrec.option_map (hjoin hq2 |>.comp Primrec.fst)
      ((primrec_f_neg.comp (primrec_f_box.comp (Primrec.snd.comp Primrec.fst)
        (primrec_f_neg.comp Primrec.snd))).to₂)).to₂
  have hb3 := Primrec.option_bind (Primrec.decode.comp hq1)
    (Primrec.option_map (hjoin hq2 |>.comp Primrec.fst)
      ((primrec_f_box.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)).to₂
  have hb4 := Primrec.option_bind (hjoin hq1)
    (Primrec.option_map (hjoin hq2 |>.comp Primrec.fst)
      ((primrec_f_neg.comp (primrec_f_and.comp (primrec_f_neg.comp (Primrec.snd.comp Primrec.fst))
        (primrec_f_neg.comp Primrec.snd))).to₂)).to₂
  have hb5 := Primrec.option_bind (hjoin hq1)
    (Primrec.option_map (hjoin hq2 |>.comp Primrec.fst)
      ((primrec_f_and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)).to₂
  refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hb0
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hb1
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) hb2
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) hb3
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) hb4 hb5))))
private theorem cf_ddn_dia {P α : Type*} (x : ModalChar α) (A : ClassicalFormula P α) :
    (A.dia x).ddn = (A.ddn.neg.box x).neg := rfl
private theorem cf_ddn_box {P α : Type*} (x : ModalChar α) (A : ClassicalFormula P α) :
    (A.box x).ddn = A.ddn.box x := rfl
private theorem cf_ddn_or {P α : Type*} (A B : ClassicalFormula P α) :
    (A.or B).ddn = (A.ddn.neg.and B.ddn.neg).neg := rfl
private theorem cf_ddn_and {P α : Type*} (A B : ClassicalFormula P α) :
    (A.and B).ddn = A.ddn.and B.ddn := rfl
private theorem ddnStepFun_spec (P α : Type*) [Primcodable P] [Primcodable α] (n : ℕ) :
    ddnStepFun P α (List.map (fun m => (cfUncode (P := P) (α := α) m).map ClassicalFormula.ddn)
      (List.range n)) = (cfUncode (P := P) (α := α) n).map ClassicalFormula.ddn := by
  unfold ddnStepFun; simp only [List.length_map, List.length_range]
  rw [cfUncode]; split_ifs with h0 h1 h2 h3 h4
  · simp [Option.map_map]; rfl
  · simp [Option.map_map]; rfl
  · have hlt := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.join_some]
    cases Encodable.decode (α := ModalChar α) (n / 6).unpair.1 <;> simp
    cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cf_ddn_dia]
  · have hlt := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.join_some]
    cases Encodable.decode (α := ModalChar α) (n / 6).unpair.1 <;> simp
    cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cf_ddn_box]
  · have hlt1 := pair_l_lt_of_div (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some, Option.join_some]
    cases cfUncode (P := P) (α := α) (n / 6).unpair.1 <;> simp
    cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cf_ddn_or]
  · have hlt1 := pair_l_lt_of_div (n := n) (by omega)
    have hlt2 := pair_r_lt_of_div (n := n) (by omega)
    simp only [List.getElem?_map, List.getElem?_range hlt1, List.getElem?_range hlt2,
      Option.map_some, Option.join_some]
    cases cfUncode (P := P) (α := α) (n / 6).unpair.1 <;> simp
    cases cfUncode (P := P) (α := α) (n / 6).unpair.2 <;> simp [cf_ddn_and]
/-- The modal double-negation translation $A \mapsto A^\mathrm{N}$ is primitive recursive. -/
theorem primrec_classicalFormula_ddn {P α : Type*} [Primcodable P] [Primcodable α] :
    Primrec (ClassicalFormula.ddn : ClassicalFormula P α → Formula P α) := by
  have hf : Primrec fun n => (cfUncode (P := P) (α := α) n).map ClassicalFormula.ddn :=
    (Primrec.nat_strong_rec (fun _ n => (cfUncode (P := P) (α := α) n).map ClassicalFormula.ddn)
      (g := fun _ hist => some (ddnStepFun P α hist))
      (Primrec.option_some.comp ((primrec_ddnStepFun P α).comp Primrec.snd))
      fun _ n => by simp [ddnStepFun_spec P α n]).comp (Primrec.const ()) Primrec.id
  exact Primrec.option_some_iff.mp <| (hf.comp Primrec.encode).of_eq fun A => by
    change (cfUncode (cfCode A)).map ClassicalFormula.ddn = some A.ddn
    rw [cfUncode_cfCode, Option.map_some]
end SyntaxCoding


/-! ### Main Undecidability Theorems -/

section UndecidabilityTheorems
private def incStep (p : List Bool × List Bool) (b : Bool) : List Bool × List Bool :=
  (cond b (false :: p.1) (true :: p.2), b :: p.2)
private theorem incStep_foldl :
    ∀ bs : List Bool, bs.reverse.foldl incStep ([true], []) = (incBinaryBits bs, bs)
  | [] => by simp
  | b :: bs => by
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, incStep_foldl bs]
    cases b <;> simp [incStep]
private theorem primrec_incBinaryBits : Primrec incBinaryBits := by
  have hst : Primrec₂ incStep := ((Primrec.cond Primrec.snd
      (Primrec.list_cons.comp (Primrec.const false) (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.const true) (Primrec.snd.comp Primrec.fst))).pair
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
  exact (Primrec.fst.comp <| Primrec.list_foldl Primrec.list_reverse (Primrec.const ([true], []))
    (Primrec.to₂ <| hst.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).of_eq fun bs => by rw [incStep_foldl]
private theorem diaStr_eq_foldl {P α : Type*} (B : ClassicalFormula P α) :
    ∀ cs : List (ModalChar α),
      ClassicalFormula.diaStr cs B = cs.reverse.foldl (fun acc c => acc.dia c) B
  | [] => rfl
  | c :: cs => by simp [ClassicalFormula.diaStr, List.foldl_append, ← diaStr_eq_foldl B cs]
private theorem primrec_undecFormula : Primrec undecFormula := by
  rcases undecFormula_decomp with ⟨A_pre, A_post, c_head, c_sep, c_bit0, c_bit1, hdec⟩
  have hit := Primrec.list_reverse.comp <| Primrec.nat_iterate Primrec.id
    (Primrec.const ([] : List Bool)) (primrec_incBinaryBits.comp Primrec.snd).to₂
  have hchars : Primrec (fun e : ℕ => c_head ::
      ((incBinaryBits^[e] []).reverse.map (fun b => cond b c_bit1 c_bit0) ++ [c_sep])) :=
    Primrec.list_cons.comp (Primrec.const c_head) <| Primrec.list_append.comp
      (Primrec.list_map hit
        ((Primrec.cond Primrec.snd (Primrec.const c_bit1) (Primrec.const c_bit0)).to₂))
      (Primrec.const [c_sep])
  have hdia := (Primrec.list_foldl (Primrec.list_reverse.comp hchars) (Primrec.const A_post)
    (Primrec.to₂ <| primrec_cf_dia.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd))).of_eq fun e => (diaStr_eq_foldl A_post _).symm
  exact (primrec_cf_or.comp (Primrec.const A_pre.neg) hdia).of_eq fun e => (hdec e).symm
/-- Theoremhood in the fixed finite classical grammar logic `undecClassicalAxioms` is
undecidable. -/
theorem classical_fixed_logic_undecidable :
    ¬ ComputablePred (fun A : ClassicalFormula ℕ ℕ => KmThm {ax | ax ∈ undecClassicalAxioms} A) :=
  fun ⟨hdec, hcomp⟩ => undecFormula_kmThm_undecidable
    ⟨fun e => hdec (undecFormula e), hcomp.comp primrec_undecFormula.to_comp⟩
/-- Semantic validity in the fixed finite classical grammar logic `undecClassicalAxioms` is
undecidable. -/
theorem classical_fixed_valid_undecidable : ¬ ComputablePred
      (fun A : ClassicalFormula ℕ ℕ => ClassicalValid {ax | ax ∈ undecClassicalAxioms} A) :=
  fun h => classical_fixed_logic_undecidable (h.of_eq fun _ => kmThm_iff_classicalValid.symm)
/-- General theoremhood in classical grammar logics over finite axiom lists `(𝒜, A)` is
undecidable. -/
theorem classical_general_thm_undecidable :
    ¬ ComputablePred (fun p : List (AxiomSchema ℕ) × ClassicalFormula ℕ ℕ =>
      KmThm {ax | ax ∈ p.1} p.2) :=
  fun ⟨hdec, hcomp⟩ => classical_fixed_logic_undecidable ⟨fun A => hdec (undecClassicalAxioms, A),
      hcomp.comp ((Primrec.const undecClassicalAxioms).pair Primrec.id).to_comp⟩
/-- General semantic validity in classical grammar logics over finite axiom lists `(𝒜, A)` is
undecidable. -/
theorem classical_general_valid_undecidable :
    ¬ ComputablePred (fun p : List (AxiomSchema ℕ) × ClassicalFormula ℕ ℕ =>
      ClassicalValid {ax | ax ∈ p.1} p.2) :=
  fun h => classical_general_thm_undecidable (h.of_eq fun _ => kmThm_iff_classicalValid.symm)
/-- Theoremhood in the fixed finite intuitionistic grammar logic `undecClassicalAxioms` is
undecidable. -/
theorem intuitionistic_fixed_logic_undecidable :
    ¬ ComputablePred (fun A : Formula ℕ ℕ => IKmThm {ax | ax ∈ undecClassicalAxioms} A) := by
  intro ⟨hdec, hcomp⟩
  have hp : ComputablePred (fun A : ClassicalFormula ℕ ℕ =>
      IKmThm {ax | ax ∈ undecClassicalAxioms} A.ddn) :=
    ⟨fun A => hdec A.ddn, hcomp.comp primrec_classicalFormula_ddn.to_comp⟩
  exact classical_fixed_logic_undecidable (hp.of_eq fun A => (kmThm_iff_ikmThm_ddn A).symm)
/-- General theoremhood in intuitionistic grammar logics over finite axiom lists `(𝒜, A)` is
undecidable. -/
theorem intuitionistic_general_thm_undecidable :
    ¬ ComputablePred (fun p : List (AxiomSchema ℕ) × Formula ℕ ℕ => IKmThm {ax | ax ∈ p.1} p.2) :=
  fun ⟨hdec, hcomp⟩ => intuitionistic_fixed_logic_undecidable
    ⟨fun A => hdec (undecClassicalAxioms, A),
      hcomp.comp ((Primrec.const undecClassicalAxioms).pair Primrec.id).to_comp⟩
/-- General semantic validity in intuitionistic grammar logics over finite axiom lists `(𝒜, A)` is
undecidable. -/
theorem intuitionistic_general_valid_undecidable :
    ¬ ComputablePred (fun p : List (AxiomSchema ℕ) × Formula ℕ ℕ => Valid {ax | ax ∈ p.1} p.2) :=
  fun h => intuitionistic_general_thm_undecidable (h.of_eq fun _ => ikmThm_iff_valid.symm)

end UndecidabilityTheorems
end Papers.arxiv_2210_17139
