module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Semantics
public import Papers.arxiv_2206_09020.Calculus

/-!
# Soundness of `G3ALC*` and Non-Vacuity Witnesses

Soundness of the repaired labelled sequent calculus `G3ALC*` (`thm:G3ALC*-sound-complete` forward
direction), the schema-level functionality closure rule `functClosureRule_schema`, and concrete
2-element model and derivation witnesses verifying joint satisfiability of the full extension
calculus profile `allExtCalcSpec`.

## Main declarations

- `functClosureRule_schema`: contracted functionality closure rule instantiated with `functSchema`.
- `deriv_sound`, `derivable_sound`, `derivableLe_sound`: soundness of `Deriv`, `Derivable`, and
  `DerivableLe` under standard Lean axioms (`body-2.tex`, `thm:G3ALC*-sound-complete`).
- `DemoRel`, `allExtCalcSpec`, `allExtCalcSpec_isWellFormed`: well-formed calculus profile enabling
  all 11 optional extensions and all six canonical RRA schemata.
- `demoInterp`, `demoTransDeriv`, `demoGCIExDeriv`: non-trivial 2-element interpretation and
  concrete derivations with joint antecedent satisfiability and `derivable_sound` applications.

## Source correspondence

- `body-2.tex`: forward
  soundness direction.
- `appendix.tex` (lines 4–25): functionality closure rule.

## Formalization Notes

Soundness holds directly for the repaired `Deriv` calculus; see
`Papers/arxiv_2206_09020/README.md#formalization-notes` for the compiled-source rule bugs
repaired in `Calculus.lean`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄ u₅

section Helpers

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

private lemma forall_mem_cons_of {α : Type*} {p : α → Prop} {x : α} {m : Multiset α}
    (hx : p x) (hm : ∀ y ∈ m, p y) : ∀ y ∈ x ::ₘ m, p y := by
  intro y hy
  simp only [Multiset.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hm y hy

private lemma forall_mem_tail {α : Type*} {p : α → Prop} {x : α} {m : Multiset α}
    (hm : ∀ y ∈ x ::ₘ m, p y) : ∀ y ∈ m, p y :=
  fun y hy => hm y (Multiset.mem_cons_of_mem hy)

private lemma soundness_eq_of_not_injective {m : ℕ} {schemas : RelSym → Option DDRSchema}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {b : Fin m → Ind}
    (hnotinj : ¬ Function.Injective (fun i => I.interpInd (b i)))
    (hantEF : ∀ F ∈ R, SatisfiesEF schemas I F) (hantIF : ∀ X ∈ S, SatisfiesIF I X)
    (ih : ∀ i j : Fin m, i < j → SatisfiesSequent schemas I ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
    (∃ X ∈ P, SatisfiesIF I X) ∨ (∃ F ∈ Q, SatisfiesEF schemas I F) := by
  simp only [Function.Injective, not_forall] at hnotinj
  rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (satisfiesSequent_iff _ _ _).mp (ih i j hij)
      ⟨forall_mem_cons_of (by simpa using hij_eq) hantEF, hantIF⟩
  · exact (hij_ne rfl).elim
  · exact (satisfiesSequent_iff _ _ _).mp (ih j i hji)
      ⟨forall_mem_cons_of (by simpa using hij_eq.symm) hantEF, hantIF⟩

variable [DecidableEq Ind]

private lemma notMem_indsSequent_parts {s : Sequent CName RName Ind RelSym} {b : Ind}
    (hb : b ∉ indsSequent s) :
    (∀ F ∈ s.antEF, b ∉ indsEF F) ∧ (∀ X ∈ s.antIF, b ∉ indsIF X) ∧
      (∀ X ∈ s.conIF, b ∉ indsIF X) ∧ (∀ F ∈ s.conEF, b ∉ indsEF F) := by
  rw [mem_indsSequent_iff] at hb
  push Not at hb
  exact hb

private lemma satisfies_rebind_antEF {schemas : RelSym → Option DDRSchema}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind} {b : Ind} (d : I.dom)
    {R : Multiset (ExtFormula CName RName Ind RelSym)} (hb : ∀ F ∈ R, b ∉ indsEF F)
    (h : ∀ F ∈ R, SatisfiesEF schemas I F) :
    ∀ F ∈ R, SatisfiesEF schemas (I.rebind b d) F :=
  fun F hF => (SatisfiesEF_rebind_of_notMem schemas I d (hb F hF)).mpr (h F hF)

private lemma satisfies_rebind_antIF
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind} {b : Ind} (d : I.dom)
    {S : Multiset (IntFormula CName RName Ind)} (hb : ∀ X ∈ S, b ∉ indsIF X)
    (h : ∀ X ∈ S, SatisfiesIF I X) :
    ∀ X ∈ S, SatisfiesIF (I.rebind b d) X :=
  fun X hX => (SatisfiesIF_rebind_of_notMem I d (hb X hX)).mpr (h X hX)

private lemma satisfies_rebind_con {schemas : RelSym → Option DDRSchema}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind} {b : Ind} (d : I.dom)
    {P : Multiset (IntFormula CName RName Ind)} {Q : Multiset (ExtFormula CName RName Ind RelSym)}
    (hbP : ∀ X ∈ P, b ∉ indsIF X) (hbQ : ∀ F ∈ Q, b ∉ indsEF F)
    (h : (∃ X ∈ P, SatisfiesIF (I.rebind b d) X) ∨
      (∃ F ∈ Q, SatisfiesEF schemas (I.rebind b d) F)) :
    (∃ X ∈ P, SatisfiesIF I X) ∨ (∃ F ∈ Q, SatisfiesEF schemas I F) := by
  rcases h with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
  · exact .inl ⟨X, hX, (SatisfiesIF_rebind_of_notMem I d (hbP X hX)).mp hsat⟩
  · exact .inr ⟨F, hF, (SatisfiesEF_rebind_of_notMem schemas I d (hbQ F hF)).mp hsat⟩

private lemma satisfies_rebindFun_antEF {m : ℕ} {schemas : RelSym → Option DDRSchema}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind} (f : Fin m → Ind) (g : Fin m → I.dom)
    {R : Multiset (ExtFormula CName RName Ind RelSym)} (hf : ∀ i, ∀ F ∈ R, f i ∉ indsEF F)
    (h : ∀ F ∈ R, SatisfiesEF schemas I F) :
    ∀ F ∈ R, SatisfiesEF schemas (I.rebindFun f g) F :=
  fun F hF =>
    (SatisfiesEF_rebindFun_of_forall_notMem schemas I f g fun i => hf i F hF).mpr (h F hF)

private lemma satisfies_rebindFun_antIF {m : ℕ}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind} (f : Fin m → Ind) (g : Fin m → I.dom)
    {S : Multiset (IntFormula CName RName Ind)} (hf : ∀ i, ∀ X ∈ S, f i ∉ indsIF X)
    (h : ∀ X ∈ S, SatisfiesIF I X) :
    ∀ X ∈ S, SatisfiesIF (I.rebindFun f g) X :=
  fun X hX =>
    (SatisfiesIF_rebindFun_of_forall_notMem I f g fun i => hf i X hX).mpr (h X hX)

private lemma ddAtom_evalSem_rebindFun {m : ℕ}
    (I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind) (f : Fin m → Ind) (g : Fin m → I.dom)
    (roles : List (Role RName)) {l k : ℕ} (h : Fin k → I.dom) (A : DDAtom l k) :
    A.evalSem (I.rebindFun f g) roles h ↔ A.evalSem I roles h := by
  cases A with
  | role idx a b =>
    rw [DDAtom.evalSem_role (I.rebindFun f g) roles h idx a b,
      DDAtom.evalSem_role I roles h idx a b, Role.interp_rebindFun]
    exact Iff.rfl
  | eq a b =>
    rw [DDAtom.evalSem_eq (I.rebindFun f g) roles h a b, DDAtom.evalSem_eq I roles h a b]
    exact Iff.rfl

private lemma satisfiesEF_rebindFun_roleList {m : ℕ} {schemas : RelSym → Option DDRSchema}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind}
    {r : Role RName} {a : Ind} {b : Fin m → Ind} {g : Fin m → I.dom}
    (hinj : Function.Injective b) (hba : ∀ i, a ≠ b i)
    (hg : ∀ i, (I.interpInd a, g i) ∈ Role.interp I r) :
    ∀ F ∈ Multiset.ofList (List.ofFn fun i : Fin m =>
      (ExtFormula.role r a (b i) : ExtFormula CName RName Ind RelSym)),
      SatisfiesEF schemas (I.rebindFun b g) F := by
  intro F hF
  simp only [Multiset.mem_coe, List.mem_ofFn] at hF
  rcases hF with ⟨i, rfl⟩
  simp only [satisfiesEF_role, Role.interp_rebindFun,
    Interpretation.rebindFun_interpInd_of_ne I b g hba,
    Interpretation.rebindFun_interpInd_apply I g hinj i]
  exact hg i

private lemma not_satisfiesEF_rebindFun_ltEqList {m : ℕ} {schemas : RelSym → Option DDRSchema}
    {I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind}
    {b : Fin m → Ind} {g : Fin m → I.dom}
    (hinj : Function.Injective b) (hginj : Function.Injective g)
    {F : ExtFormula CName RName Ind RelSym}
    (hF : F ∈ Multiset.ofList (ltEqList (CName := CName) (RName := RName) (RelSym := RelSym) b)) :
    ¬ SatisfiesEF schemas (I.rebindFun b g) F := by
  intro hsat
  simp only [Multiset.mem_coe, mem_ltEqList_iff] at hF
  rcases hF with ⟨i, j, hij, rfl⟩
  simp only [satisfiesEF_eq, Interpretation.rebindFun_interpInd_apply I g hinj i,
    Interpretation.rebindFun_interpInd_apply I g hinj j] at hsat
  exact ne_of_lt hij (hginj hsat)

end Helpers

private theorem deriv_sound_aux {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] {cfg : CalcSpec RelSym}
    {s : Sequent CName RName Ind RelSym} (d : Deriv cfg s)
    (I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind)
    (hantEF : ∀ F ∈ s.antEF, SatisfiesEF cfg.ddrSchema I F)
    (hantIF : ∀ X ∈ s.antIF, SatisfiesIF I X) :
    (∃ X ∈ s.conIF, SatisfiesIF I X) ∨ (∃ F ∈ s.conEF, SatisfiesEF cfg.ddrSchema I F) := by
  match d with
  | .idc hL hR => exact .inl ⟨_, hR, hantIF _ hL⟩
  | .idrRole hL hR => exact .inr ⟨_, hR, hantEF _ hL⟩
  | .idrEq _ hL hR => exact .inr ⟨_, hR, hantEF _ hL⟩
  | .botl h =>
    have hbot := hantIF _ h
    simp at hbot
  | .topr h => exact .inl ⟨_, h, by simp⟩
  | .botr d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · rcases Multiset.mem_cons.mp hX with rfl | hX
      · simp at hsat
      · exact .inl ⟨X, hX, hsat⟩
    · exact .inr ⟨F, hF, hsat⟩
  | .topl d => exact deriv_sound_aux d I hantEF (forall_mem_cons_of (by simp) hantIF)
  | .negl d =>
    have hneg := hantIF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesIF_def, Concept.interp_neg, Set.mem_compl_iff] at hneg
    rcases deriv_sound_aux d I hantEF (forall_mem_tail hantIF) with
      ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · rcases Multiset.mem_cons.mp hX with rfl | hX
      · exact (hneg (by simpa using hsat)).elim
      · exact .inl ⟨X, hX, hsat⟩
    · exact .inr ⟨F, hF, hsat⟩
  | .negr (a := a) (A := A) d =>
    by_cases hA : SatisfiesIF I ⟨a, A⟩
    · rcases deriv_sound_aux d I hantEF (forall_mem_cons_of hA hantIF) with
        ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, Multiset.mem_cons_of_mem hX, hsat⟩
      · exact .inr ⟨F, hF, hsat⟩
    · exact .inl ⟨⟨a, .neg A⟩, Multiset.mem_cons_self _ _, by simpa using hA⟩
  | .disl d₁ d₂ =>
    have hdis := hantIF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesIF_def, Concept.interp_dis, Set.mem_union] at hdis
    rcases hdis with hA | hB
    · exact deriv_sound_aux d₁ I hantEF
        (forall_mem_cons_of (by simpa using hA) (forall_mem_tail hantIF))
    · exact deriv_sound_aux d₂ I hantEF
        (forall_mem_cons_of (by simpa using hB) (forall_mem_tail hantIF))
  | .disr d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · simp only [Multiset.mem_cons] at hX
      rcases hX with rfl | rfl | hX
      · exact .inl ⟨_, Multiset.mem_cons_self _ _, by simp [by simpa using hsat]⟩
      · exact .inl ⟨_, Multiset.mem_cons_self _ _, by simp [by simpa using hsat]⟩
      · exact .inl ⟨X, Multiset.mem_cons_of_mem hX, hsat⟩
    · exact .inr ⟨F, hF, hsat⟩
  | .conl d =>
    have hcon := hantIF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesIF_def, Concept.interp_con, Set.mem_inter_iff] at hcon
    exact deriv_sound_aux d I hantEF
      (forall_mem_cons_of (by simpa using hcon.1)
        (forall_mem_cons_of (by simpa using hcon.2) (forall_mem_tail hantIF)))
  | .conr d₁ d₂ =>
    rcases deriv_sound_aux d₁ I hantEF hantIF with ⟨X, hX, hsat₁⟩ | ⟨F, hF, hsat⟩
    · rcases Multiset.mem_cons.mp hX with rfl | hX
      · rcases deriv_sound_aux d₂ I hantEF hantIF with ⟨Y, hY, hsat₂⟩ | ⟨F, hF, hsat⟩
        · rcases Multiset.mem_cons.mp hY with rfl | hY
          · exact .inl ⟨_, Multiset.mem_cons_self _ _,
              by simp [by simpa using hsat₁, by simpa using hsat₂]⟩
          · exact .inl ⟨Y, Multiset.mem_cons_of_mem hY, hsat₂⟩
        · exact .inr ⟨F, hF, hsat⟩
      · exact .inl ⟨X, Multiset.mem_cons_of_mem hX, hsat₁⟩
    · exact .inr ⟨F, hF, hsat⟩
  | .gcil (a := a) (A := A) (B := B) hgci d₁ d₂ =>
    have hsub := hantEF _ hgci
    simp only [satisfiesEF_gci] at hsub
    rcases deriv_sound_aux d₁ I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · rcases Multiset.mem_cons.mp hX with rfl | hX
      · have hB : SatisfiesIF I ⟨a, B⟩ := by
          simp only [satisfiesIF_def] at hsat ⊢
          exact hsub hsat
        exact deriv_sound_aux d₂ I hantEF (forall_mem_cons_of hB hantIF)
      · exact .inl ⟨X, hX, hsat⟩
    · exact .inr ⟨F, hF, hsat⟩
  | .gcir (b := b) (A := A) (B := B) hb d =>
    by_cases hgci : SatisfiesEF cfg.ddrSchema I (.gci A B)
    · exact .inr ⟨.gci A B, Multiset.mem_cons_self _ _, hgci⟩
    · simp only [satisfiesEF_gci, Set.not_subset] at hgci
      rcases hgci with ⟨x, hxA, hxB⟩
      rcases notMem_indsSequent_parts hb with ⟨hbR, hbS, hbP, hbQ'⟩
      have hbgci : b ∉ indsEF (RelSym := RelSym) (.gci A B) :=
        hbQ' (.gci A B) (Multiset.mem_cons_self _ _)
      simp only [indsEF_gci, Finset.mem_union, not_or] at hbgci
      have hcon := deriv_sound_aux d (I.rebind b x)
        (satisfies_rebind_antEF x hbR hantEF)
        (forall_mem_cons_of (by
          simp only [satisfiesIF_def, Interpretation.rebind_interpInd_self,
            Concept.interp_rebind_of_notMem I x hbgci.1]
          exact hxA) (satisfies_rebind_antIF x hbS hantIF))
      rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · rcases Multiset.mem_cons.mp hX with rfl | hX
        · simp only [satisfiesIF_def, Interpretation.rebind_interpInd_self,
            Concept.interp_rebind_of_notMem I x hbgci.2] at hsat
          exact (hxB hsat).elim
        · exact .inl ⟨X, hX, (SatisfiesIF_rebind_of_notMem I x (hbP X hX)).mp hsat⟩
      · exact .inr ⟨F, Multiset.mem_cons_of_mem hF,
          (SatisfiesEF_rebind_of_notMem cfg.ddrSchema I x
            (hbQ' F (Multiset.mem_cons_of_mem hF))).mp hsat⟩
  | .exl (r := r) (a := a) (b := b) (A := A) hb d =>
    have hex := hantIF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesIF_def, Concept.interp_ex, Set.mem_ofPred_eq] at hex
    rcases hex with ⟨x, hrx, hxA⟩
    rcases notMem_indsSequent_parts hb with ⟨hbR, hbS', hbP, hbQ⟩
    have hbex : b ∉ indsIF ⟨a, .ex r A⟩ := hbS' ⟨a, .ex r A⟩ (Multiset.mem_cons_self _ _)
    simp only [indsIF_def, Finset.mem_insert, indsConcept_ex, not_or] at hbex
    have hrol : SatisfiesEF cfg.ddrSchema (I.rebind b x) (.role r a b) := by
      simp only [satisfiesEF_role, Role.interp_rebind, Interpretation.rebind_interpInd_self,
        Interpretation.rebind_interpInd_of_ne I x (Ne.symm hbex.1)]
      exact hrx
    have hA' : SatisfiesIF (I.rebind b x) ⟨b, A⟩ := by
      simp only [satisfiesIF_def, Interpretation.rebind_interpInd_self,
        Concept.interp_rebind_of_notMem I x hbex.2]
      exact hxA
    exact satisfies_rebind_con x hbP hbQ <| deriv_sound_aux d (I.rebind b x)
      (forall_mem_cons_of hrol (satisfies_rebind_antEF x hbR hantEF))
      (forall_mem_cons_of hA'
        (satisfies_rebind_antIF x (forall_mem_tail hbS') (forall_mem_tail hantIF)))
  | .exr hr hA d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · rcases Multiset.mem_cons.mp hX with rfl | hX
      · have hrol := hantEF _ hr
        simp only [satisfiesEF_role] at hrol
        simp only [satisfiesIF_def] at hsat
        exact .inl ⟨_, hA, by
          simp only [satisfiesIF_def, Concept.interp_ex, Set.mem_ofPred_eq]
          exact ⟨_, hrol, hsat⟩⟩
      · exact .inl ⟨X, hX, hsat⟩
    · exact .inr ⟨F, hF, hsat⟩
  | .alll hr hA d =>
    have hrol := hantEF _ hr
    have hall := hantIF _ hA
    simp only [satisfiesEF_role] at hrol
    simp only [satisfiesIF_def, Concept.interp_all, Set.mem_ofPred_eq] at hall
    exact deriv_sound_aux d I hantEF
      (forall_mem_cons_of (by simpa [satisfiesIF_def] using hall _ hrol) hantIF)
  | .allr (r := r) (a := a) (b := b) (A := A) hb d =>
    by_cases hall : SatisfiesIF I ⟨a, .all r A⟩
    · exact .inl ⟨⟨a, .all r A⟩, Multiset.mem_cons_self _ _, hall⟩
    · simp only [satisfiesIF_def, Concept.interp_all, Set.mem_ofPred_eq, not_forall] at hall
      rcases hall with ⟨x, hrx, hxA⟩
      rcases notMem_indsSequent_parts hb with ⟨hbR, hbS, hbP', hbQ⟩
      have hball : b ∉ indsIF ⟨a, .all r A⟩ := hbP' ⟨a, .all r A⟩ (Multiset.mem_cons_self _ _)
      simp only [indsIF_def, Finset.mem_insert, indsConcept_all, not_or] at hball
      have hrol : SatisfiesEF cfg.ddrSchema (I.rebind b x) (.role r a b) := by
        simp only [satisfiesEF_role, Role.interp_rebind, Interpretation.rebind_interpInd_self,
          Interpretation.rebind_interpInd_of_ne I x (Ne.symm hball.1)]
        exact hrx
      have hcon := deriv_sound_aux d (I.rebind b x)
        (forall_mem_cons_of hrol (satisfies_rebind_antEF x hbR hantEF))
        (satisfies_rebind_antIF x hbS hantIF)
      rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · rcases Multiset.mem_cons.mp hX with rfl | hX
        · simp only [satisfiesIF_def, Interpretation.rebind_interpInd_self,
            Concept.interp_rebind_of_notMem I x hball.2] at hsat
          exact (hxA hsat).elim
        · exact .inl ⟨X, Multiset.mem_cons_of_mem hX,
            (SatisfiesIF_rebind_of_notMem I x
              (hbP' X (Multiset.mem_cons_of_mem hX))).mp hsat⟩
      · exact .inr ⟨F, hF, (SatisfiesEF_rebind_of_notMem cfg.ddrSchema I x (hbQ F hF)).mp hsat⟩
  | .ddrl (roles := roles) (sch := sch) (f := f) hsch _ hrra hant d =>
    have hrra_sat := hantEF _ hrra
    simp only [satisfiesEF_rra, hsch] at hrra_sat
    have hsat_sch := hrra_sat.2
    rw [ddrSchema_satisfies_iff] at hsat_sch
    have hg_ant : ∀ x ∈ sch.ant, x.evalSem I roles (fun j => I.interpInd (f j)) :=
      fun x hx => (satisfiesEF_ddAtom_evalSyntax cfg.ddrSchema I roles f x).mp
        (hantEF _ (hant x hx))
    rcases hsat_sch (fun j => I.interpInd (f j)) hg_ant with ⟨G, hGmem, hGsem⟩
    rcases List.mem_iff_getElem.mp hGmem with ⟨idx, hidx, rfl⟩
    have hcon_sat :=
      (satisfiesEF_ddAtom_evalSyntax cfg.ddrSchema I roles f sch.con[idx]).mpr hGsem
    exact deriv_sound_aux (d ⟨idx, hidx⟩) I (forall_mem_cons_of hcon_sat hantEF) hantIF
  | .ddrr (rel := rel) (roles := roles) (sch := sch) (f := f) hsch hlen hinj hf d =>
    by_cases hrra : SatisfiesEF cfg.ddrSchema I (.rra rel roles)
    · exact .inr ⟨.rra rel roles, Multiset.mem_cons_self _ _, hrra⟩
    · simp only [satisfiesEF_rra, hsch, hlen, true_and] at hrra
      rw [ddrSchema_satisfies_iff] at hrra
      push Not at hrra
      rcases hrra with ⟨g, hgant, hgcon⟩
      have hfR : ∀ i, ∀ F ∈ _, f i ∉ indsEF F := fun i => (notMem_indsSequent_parts (hf i)).1
      have hfS : ∀ i, ∀ X ∈ _, f i ∉ indsIF X := fun i => (notMem_indsSequent_parts (hf i)).2.1
      have hfP : ∀ i, ∀ X ∈ _, f i ∉ indsIF X :=
        fun i => (notMem_indsSequent_parts (hf i)).2.2.1
      have hfQ : ∀ i, ∀ F ∈ _, f i ∉ indsEF F :=
        fun i F hF => (notMem_indsSequent_parts (hf i)).2.2.2 F (Multiset.mem_cons_of_mem hF)
      have hind : (fun i => (I.rebindFun f g).interpInd (f i)) = g :=
        funext fun i => Interpretation.rebindFun_interpInd_apply I g hinj i
      have hcon := deriv_sound_aux d (I.rebindFun f g)
        (fun F hF => by
          simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hF
          rcases hF with ⟨A, hA, rfl⟩ | hF
          · rw [satisfiesEF_ddAtom_evalSyntax, hind]
            exact (ddAtom_evalSem_rebindFun I f g roles g A).mpr (hgant A hA)
          · exact satisfies_rebindFun_antEF f g hfR hantEF F hF)
        (satisfies_rebindFun_antIF f g hfS hantIF)
      rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, hX,
          (SatisfiesIF_rebindFun_of_forall_notMem I f g fun i => hfP i X hX).mp hsat⟩
      · simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hF
        rcases hF with ⟨G, hG, rfl⟩ | hF
        · rw [satisfiesEF_ddAtom_evalSyntax, hind] at hsat
          exact (hgcon G hG ((ddAtom_evalSem_rebindFun I f g roles g G).mp hsat)).elim
        · exact .inr ⟨F, Multiset.mem_cons_of_mem hF,
            (SatisfiesEF_rebindFun_of_forall_notMem cfg.ddrSchema I f g
              fun i => hfQ i F hF).mp hsat⟩
  | .compl _ (r := r) (s := s) (a := a) (b := b) (c := c) hb d =>
    have hcomp := hantEF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesEF_comp] at hcomp
    rcases hcomp with ⟨x, hrx, hxs⟩
    rcases notMem_indsSequent_parts hb with ⟨hbR', hbS, hbP, hbQ⟩
    have hbcomp : b ∉ indsEF (CName := CName) (RelSym := RelSym) (.comp r s a c) :=
      hbR' (.comp r s a c) (Multiset.mem_cons_self _ _)
    simp only [indsEF_comp, Finset.mem_insert, Finset.mem_singleton, not_or] at hbcomp
    have hrab : SatisfiesEF cfg.ddrSchema (I.rebind b x) (mkRoleAtom r a b) := by
      rw [satisfiesEF_mkRoleAtom]
      simp only [RoleExpr.interp_rebind, Interpretation.rebind_interpInd_self,
        Interpretation.rebind_interpInd_of_ne I x (Ne.symm hbcomp.1)]
      exact hrx
    have hsbc : SatisfiesEF cfg.ddrSchema (I.rebind b x) (mkRoleAtom s b c) := by
      rw [satisfiesEF_mkRoleAtom]
      simp only [RoleExpr.interp_rebind, Interpretation.rebind_interpInd_self,
        Interpretation.rebind_interpInd_of_ne I x (Ne.symm hbcomp.2)]
      exact hxs
    exact satisfies_rebind_con x hbP hbQ <| deriv_sound_aux d (I.rebind b x)
      (forall_mem_cons_of hrab
        (forall_mem_cons_of hsbc
          (satisfies_rebind_antEF x (forall_mem_tail hbR') (forall_mem_tail hantEF))))
      (satisfies_rebind_antIF x hbS hantIF)
  | .compr _ hr d₁ d₂ =>
    rcases deriv_sound_aux d₁ I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat₁⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · rcases deriv_sound_aux d₂ I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat₂⟩
        · exact .inl ⟨X, hX, hsat⟩
        · rcases Multiset.mem_cons.mp hF with rfl | hF
          · rw [satisfiesEF_mkRoleAtom] at hsat₁ hsat₂
            exact .inr ⟨_, hr, by
              simp only [satisfiesEF_comp]
              exact ⟨_, hsat₁, hsat₂⟩⟩
          · exact .inr ⟨F, hF, hsat₂⟩
      · exact .inr ⟨F, hF, hsat₁⟩
  | .crial _ (rhs := rhs) (a := a) (b := b) hloc d₁ d₂ =>
    have hcria := hantEF _ hloc
    simp only [satisfiesEF_cria] at hcria
    rcases deriv_sound_aux d₁ I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · rw [satisfiesEF_mkRoleAtom] at hsat
        have hrhs : SatisfiesEF cfg.ddrSchema I (.role rhs a b) := by
          simp only [satisfiesEF_role]
          exact hcria hsat
        exact deriv_sound_aux d₂ I (forall_mem_cons_of hrhs hantEF) hantIF
      · exact .inr ⟨F, hF, hsat⟩
  | .criar _ (lhs := lhs) (rhs := rhs) (a := a) (b := b) hne ha hb d =>
    by_cases hcria : SatisfiesEF cfg.ddrSchema I (.cria lhs rhs)
    · exact .inr ⟨.cria lhs rhs, Multiset.mem_cons_self _ _, hcria⟩
    · simp only [satisfiesEF_cria, Set.not_subset] at hcria
      rcases hcria with ⟨⟨x, y⟩, hxy_lhs, hxy_rhs⟩
      rcases notMem_indsSequent_parts ha with ⟨haR, haS, haP, haQ'⟩
      rcases notMem_indsSequent_parts hb with ⟨hbR, hbS, hbP, hbQ'⟩
      have hlhs' : SatisfiesEF cfg.ddrSchema ((I.rebind a x).rebind b y) (mkRoleAtom lhs a b) := by
        rw [satisfiesEF_mkRoleAtom, RoleExpr.interp_rebind (I.rebind a x) b y,
          RoleExpr.interp_rebind I a x,
          Interpretation.rebind_interpInd_of_ne (I.rebind a x) y hne,
          Interpretation.rebind_interpInd_self,
          Interpretation.rebind_interpInd_self (I.rebind a x) b y]
        exact hxy_lhs
      have hcon := deriv_sound_aux d ((I.rebind a x).rebind b y)
        (forall_mem_cons_of hlhs'
          (satisfies_rebind_antEF (I := I.rebind a x) y hbR
            (satisfies_rebind_antEF x haR hantEF)))
        (satisfies_rebind_antIF (I := I.rebind a x) y hbS
          (satisfies_rebind_antIF x haS hantIF))
      rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, hX,
          (SatisfiesIF_rebind_of_notMem I x (haP X hX)).mp
            ((SatisfiesIF_rebind_of_notMem (I.rebind a x) y (hbP X hX)).mp hsat)⟩
      · rcases Multiset.mem_cons.mp hF with rfl | hF
        · rw [satisfiesEF_role, Role.interp_rebind (I.rebind a x) b y,
            Role.interp_rebind I a x,
            Interpretation.rebind_interpInd_of_ne (I.rebind a x) y hne,
            Interpretation.rebind_interpInd_self,
            Interpretation.rebind_interpInd_self (I.rebind a x) b y] at hsat
          exact (hxy_rhs hsat).elim
        · exact .inr ⟨F, Multiset.mem_cons_of_mem hF,
            (SatisfiesEF_rebind_of_notMem cfg.ddrSchema I x
              (haQ' F (Multiset.mem_cons_of_mem hF))).mp
              ((SatisfiesEF_rebind_of_notMem cfg.ddrSchema (I.rebind a x) y
                (hbQ' F (Multiset.mem_cons_of_mem hF))).mp hsat)⟩
  | .noml _ ha d =>
    have hnom := hantIF _ ha
    simp only [satisfiesIF_def, Concept.interp_nominal, Set.mem_singleton_iff] at hnom
    exact deriv_sound_aux d I (forall_mem_cons_of (by simpa using hnom) hantEF) hantIF
  | .nomr _ ha d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · simp only [satisfiesEF_eq] at hsat
        exact .inl ⟨_, ha, by simpa using hsat⟩
      · exact .inr ⟨F, hF, hsat⟩
  | .nomlii _ d => exact deriv_sound_aux d I hantEF (forall_mem_cons_of (by simp) hantIF)
  | .nomrii _ h => exact .inl ⟨_, h, by simp⟩
  | .invi _ hr d =>
    have hrol := hantEF _ hr
    simp only [satisfiesEF_role] at hrol
    exact deriv_sound_aux d I (forall_mem_cons_of (by simpa using hrol) hantEF) hantIF
  | .invii _ hr d =>
    have hrol := hantEF _ hr
    simp only [satisfiesEF_role, Role.interp_inv, Set.mem_ofPred_eq] at hrol
    exact deriv_sound_aux d I (forall_mem_cons_of (by simpa using hrol) hantEF) hantIF
  | .inviii _ hr d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · simp only [satisfiesEF_role, Role.interp_inv, Set.mem_ofPred_eq] at hsat
        exact .inr ⟨_, hr, by simpa using hsat⟩
      · exact .inr ⟨F, hF, hsat⟩
  | .inviv _ hr d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · simp only [satisfiesEF_role] at hsat
        exact .inr ⟨_, hr, by simpa using hsat⟩
      · exact .inr ⟨F, hF, hsat⟩
  | .qAtMostL _ (b := b) (A := A) hr hA d₁ d₂ =>
    by_cases hmem : ∀ i, I.interpInd (b i) ∈ Concept.interp I A
    · have hat := hantIF _ hA
      rw [satisfiesIF_def, mem_atMost_iff_not_injective] at hat
      have hnotinj := hat (fun i => I.interpInd (b i)) fun i =>
        ⟨by simpa using hantEF _ (hr i), hmem i⟩
      exact soundness_eq_of_not_injective hnotinj hantEF hantIF fun i j hij => by
        rw [satisfiesSequent_iff]
        rintro ⟨hR', hS'⟩
        exact deriv_sound_aux (d₂ i j hij) I hR' hS'
    · push Not at hmem
      rcases hmem with ⟨i, hi⟩
      rcases deriv_sound_aux (d₁ i) I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · rcases Multiset.mem_cons.mp hX with rfl | hX
        · exact (hi (by simpa using hsat)).elim
        · exact .inl ⟨X, hX, hsat⟩
      · exact .inr ⟨F, hF, hsat⟩
  | .qAtMostR _ (n := n) (r := r) (a := a) (A := A) (b := b) hinj hb d =>
    by_cases hat : SatisfiesIF I ⟨a, .atMost n r A⟩
    · exact .inl ⟨⟨a, .atMost n r A⟩, Multiset.mem_cons_self _ _, hat⟩
    · rw [satisfiesIF_def, mem_atMost_iff_not_injective] at hat
      push Not at hat
      rcases hat with ⟨g, hg, hginj⟩
      have hbR : ∀ i, ∀ F ∈ _, b i ∉ indsEF F := fun i => (notMem_indsSequent_parts (hb i)).1
      have hbS : ∀ i, ∀ X ∈ _, b i ∉ indsIF X := fun i => (notMem_indsSequent_parts (hb i)).2.1
      have hbP' : ∀ i, ∀ X ∈ _, b i ∉ indsIF X :=
        fun i => (notMem_indsSequent_parts (hb i)).2.2.1
      have hbQ : ∀ i, ∀ F ∈ _, b i ∉ indsEF F :=
        fun i => (notMem_indsSequent_parts (hb i)).2.2.2
      have hba : ∀ i, a ≠ b i := fun i h => by
        have hmem := hbP' i ⟨a, .atMost n r A⟩ (Multiset.mem_cons_self _ _)
        simp only [indsIF_def, Finset.mem_insert, indsConcept_atMost, not_or] at hmem
        exact hmem.1 h.symm
      have hbA : ∀ i, b i ∉ indsConcept A := fun i => by
        have hmem := hbP' i ⟨a, .atMost n r A⟩ (Multiset.mem_cons_self _ _)
        simp only [indsIF_def, Finset.mem_insert, indsConcept_atMost, not_or] at hmem
        exact hmem.2
      have hcon := deriv_sound_aux d (I.rebindFun b g)
        (fun F hF => by
          rcases Multiset.mem_add.mp hF with hF | hF
          · exact satisfiesEF_rebindFun_roleList hinj hba (fun i => (hg i).1) F hF
          · exact satisfies_rebindFun_antEF b g hbR hantEF F hF)
        (fun X hX => by
          rcases Multiset.mem_add.mp hX with hX | hX
          · simp only [Multiset.mem_coe, List.mem_ofFn] at hX
            rcases hX with ⟨i, rfl⟩
            simp only [satisfiesIF_def, Interpretation.rebindFun_interpInd_apply I g hinj i,
              Concept.interp_rebindFun_of_forall_notMem I b g hbA]
            exact (hg i).2
          · exact satisfies_rebindFun_antIF b g hbS hantIF X hX)
      rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, Multiset.mem_cons_of_mem hX,
          (SatisfiesIF_rebindFun_of_forall_notMem I b g
            fun i => hbP' i X (Multiset.mem_cons_of_mem hX)).mp hsat⟩
      · rcases Multiset.mem_add.mp hF with hF | hF
        · exact (not_satisfiesEF_rebindFun_ltEqList hinj hginj hF hsat).elim
        · exact .inr ⟨F, hF,
            (SatisfiesEF_rebindFun_of_forall_notMem cfg.ddrSchema I b g
              fun i => hbQ i F hF).mp hsat⟩
  | .qAtLeastL _ (n := n) (r := r) (a := a) (A := A) (b := b) hinj hb d =>
    have hat := hantIF _ (Multiset.mem_cons_self _ _)
    rw [satisfiesIF_def, mem_atLeast_iff_exists_injective] at hat
    rcases hat with ⟨g, hginj, hg⟩
    have hbR : ∀ i, ∀ F ∈ _, b i ∉ indsEF F := fun i => (notMem_indsSequent_parts (hb i)).1
    have hbS' : ∀ i, ∀ X ∈ _, b i ∉ indsIF X := fun i => (notMem_indsSequent_parts (hb i)).2.1
    have hbP : ∀ i, ∀ X ∈ _, b i ∉ indsIF X :=
      fun i => (notMem_indsSequent_parts (hb i)).2.2.1
    have hbQ : ∀ i, ∀ F ∈ _, b i ∉ indsEF F :=
      fun i => (notMem_indsSequent_parts (hb i)).2.2.2
    have hba : ∀ i, a ≠ b i := fun i h => by
      have hmem := hbS' i ⟨a, .atLeast n r A⟩ (Multiset.mem_cons_self _ _)
      simp only [indsIF_def, Finset.mem_insert, indsConcept_atLeast, not_or] at hmem
      exact hmem.1 h.symm
    have hbA : ∀ i, b i ∉ indsConcept A := fun i => by
      have hmem := hbS' i ⟨a, .atLeast n r A⟩ (Multiset.mem_cons_self _ _)
      simp only [indsIF_def, Finset.mem_insert, indsConcept_atLeast, not_or] at hmem
      exact hmem.2
    have hcon := deriv_sound_aux d (I.rebindFun b g)
      (fun F hF => by
        rcases Multiset.mem_add.mp hF with hF | hF
        · exact satisfiesEF_rebindFun_roleList hinj hba (fun i => (hg i).1) F hF
        · exact satisfies_rebindFun_antEF b g hbR hantEF F hF)
      (fun X hX => by
        rcases Multiset.mem_add.mp hX with hX | hX
        · simp only [Multiset.mem_coe, List.mem_ofFn] at hX
          rcases hX with ⟨i, rfl⟩
          simp only [satisfiesIF_def, Interpretation.rebindFun_interpInd_apply I g hinj i,
            Concept.interp_rebindFun_of_forall_notMem I b g hbA]
          exact (hg i).2
        · exact satisfies_rebindFun_antIF b g
            (fun i => forall_mem_tail (hbS' i)) (forall_mem_tail hantIF) X hX)
    rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX,
        (SatisfiesIF_rebindFun_of_forall_notMem I b g fun i => hbP i X hX).mp hsat⟩
    · rcases Multiset.mem_add.mp hF with hF | hF
      · exact (not_satisfiesEF_rebindFun_ltEqList hinj hginj hF hsat).elim
      · exact .inr ⟨F, hF,
          (SatisfiesEF_rebindFun_of_forall_notMem cfg.ddrSchema I b g
            fun i => hbQ i F hF).mp hsat⟩
  | .qAtLeastR _ (b := b) (A := A) hr hA d₁ d₂ =>
    by_cases hmem : ∀ i, I.interpInd (b i) ∈ Concept.interp I A
    · by_cases hinj : Function.Injective (fun i => I.interpInd (b i))
      · refine .inl ⟨_, hA, ?_⟩
        rw [satisfiesIF_def, mem_atLeast_iff_exists_injective]
        exact ⟨fun i => I.interpInd (b i), hinj, fun i =>
          ⟨by simpa using hantEF _ (hr i), hmem i⟩⟩
      · exact soundness_eq_of_not_injective hinj hantEF hantIF fun i j hij => by
          rw [satisfiesSequent_iff]
          rintro ⟨hR', hS'⟩
          exact deriv_sound_aux (d₂ i j hij) I hR' hS'
    · push Not at hmem
      rcases hmem with ⟨i, hi⟩
      rcases deriv_sound_aux (d₁ i) I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · rcases Multiset.mem_cons.mp hX with rfl | hX
        · exact (hi (by simpa using hsat)).elim
        · exact .inl ⟨X, hX, hsat⟩
      · exact .inr ⟨F, hF, hsat⟩
  | .uAtMostL _ (b := b) hr hA d =>
    have hat := hantIF _ hA
    rw [satisfiesIF_def, mem_atMost_iff_not_injective] at hat
    have hnotinj := hat (fun i => I.interpInd (b i)) fun i =>
      ⟨by simpa using hantEF _ (hr i), by simp⟩
    exact soundness_eq_of_not_injective hnotinj hantEF hantIF fun i j hij => by
      rw [satisfiesSequent_iff]
      rintro ⟨hR', hS'⟩
      exact deriv_sound_aux (d i j hij) I hR' hS'
  | .uAtMostR _ (n := n) (r := r) (a := a) (b := b) hinj hb d =>
    by_cases hat : SatisfiesIF I ⟨a, .atMost n r .top⟩
    · exact .inl ⟨⟨a, .atMost n r .top⟩, Multiset.mem_cons_self _ _, hat⟩
    · rw [satisfiesIF_def, mem_atMost_iff_not_injective] at hat
      push Not at hat
      rcases hat with ⟨g, hg, hginj⟩
      have hbR : ∀ i, ∀ F ∈ _, b i ∉ indsEF F := fun i => (notMem_indsSequent_parts (hb i)).1
      have hbS : ∀ i, ∀ X ∈ _, b i ∉ indsIF X := fun i => (notMem_indsSequent_parts (hb i)).2.1
      have hbP' : ∀ i, ∀ X ∈ _, b i ∉ indsIF X :=
        fun i => (notMem_indsSequent_parts (hb i)).2.2.1
      have hbQ : ∀ i, ∀ F ∈ _, b i ∉ indsEF F :=
        fun i => (notMem_indsSequent_parts (hb i)).2.2.2
      have hba : ∀ i, a ≠ b i := fun i h => by
        have hmem := hbP' i ⟨a, .atMost n r .top⟩ (Multiset.mem_cons_self _ _)
        simp only [indsIF_def, Finset.mem_insert, indsConcept_atMost, not_or] at hmem
        exact hmem.1 h.symm
      have hcon := deriv_sound_aux d (I.rebindFun b g)
        (fun F hF => by
          rcases Multiset.mem_add.mp hF with hF | hF
          · exact satisfiesEF_rebindFun_roleList hinj hba (fun i => (hg i).1) F hF
          · exact satisfies_rebindFun_antEF b g hbR hantEF F hF)
        (satisfies_rebindFun_antIF b g hbS hantIF)
      rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, Multiset.mem_cons_of_mem hX,
          (SatisfiesIF_rebindFun_of_forall_notMem I b g
            fun i => hbP' i X (Multiset.mem_cons_of_mem hX)).mp hsat⟩
      · rcases Multiset.mem_add.mp hF with hF | hF
        · exact (not_satisfiesEF_rebindFun_ltEqList hinj hginj hF hsat).elim
        · exact .inr ⟨F, hF,
            (SatisfiesEF_rebindFun_of_forall_notMem cfg.ddrSchema I b g
              fun i => hbQ i F hF).mp hsat⟩
  | .uAtLeastL _ (n := n) (r := r) (a := a) (b := b) hinj hb d =>
    have hat := hantIF _ (Multiset.mem_cons_self _ _)
    rw [satisfiesIF_def, mem_atLeast_iff_exists_injective] at hat
    rcases hat with ⟨g, hginj, hg⟩
    have hbR : ∀ i, ∀ F ∈ _, b i ∉ indsEF F := fun i => (notMem_indsSequent_parts (hb i)).1
    have hbS' : ∀ i, ∀ X ∈ _, b i ∉ indsIF X := fun i => (notMem_indsSequent_parts (hb i)).2.1
    have hbP : ∀ i, ∀ X ∈ _, b i ∉ indsIF X :=
      fun i => (notMem_indsSequent_parts (hb i)).2.2.1
    have hbQ : ∀ i, ∀ F ∈ _, b i ∉ indsEF F :=
      fun i => (notMem_indsSequent_parts (hb i)).2.2.2
    have hba : ∀ i, a ≠ b i := fun i h => by
      have hmem := hbS' i ⟨a, .atLeast n r .top⟩ (Multiset.mem_cons_self _ _)
      simp only [indsIF_def, Finset.mem_insert, indsConcept_atLeast, not_or] at hmem
      exact hmem.1 h.symm
    have hcon := deriv_sound_aux d (I.rebindFun b g)
      (fun F hF => by
        rcases Multiset.mem_add.mp hF with hF | hF
        · exact satisfiesEF_rebindFun_roleList hinj hba (fun i => (hg i).1) F hF
        · exact satisfies_rebindFun_antEF b g hbR hantEF F hF)
      (satisfies_rebindFun_antIF b g
        (fun i => forall_mem_tail (hbS' i)) (forall_mem_tail hantIF))
    rcases hcon with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX,
        (SatisfiesIF_rebindFun_of_forall_notMem I b g fun i => hbP i X hX).mp hsat⟩
    · rcases Multiset.mem_add.mp hF with hF | hF
      · exact (not_satisfiesEF_rebindFun_ltEqList hinj hginj hF hsat).elim
      · exact .inr ⟨F, hF,
          (SatisfiesEF_rebindFun_of_forall_notMem cfg.ddrSchema I b g
            fun i => hbQ i F hF).mp hsat⟩
  | .uAtLeastR _ (b := b) hr hA d =>
    by_cases hinj : Function.Injective (fun i => I.interpInd (b i))
    · refine .inl ⟨_, hA, ?_⟩
      rw [satisfiesIF_def, mem_atLeast_iff_exists_injective]
      exact ⟨fun i => I.interpInd (b i), hinj, fun i =>
        ⟨by simpa using hantEF _ (hr i), by simp⟩⟩
    · exact soundness_eq_of_not_injective hinj hantEF hantIF fun i j hij => by
        rw [satisfiesSequent_iff]
        rintro ⟨hR', hS'⟩
        exact deriv_sound_aux (d i j hij) I hR' hS'
  | .eql _ d => exact deriv_sound_aux d I (forall_mem_cons_of (by simp) hantEF) hantIF
  | .eqr _ h => exact .inr ⟨_, h, by simp⟩
  | .eqeucl _ hab hac d =>
    have hab_eq := hantEF _ hab
    have hac_eq := hantEF _ hac
    simp only [satisfiesEF_eq] at hab_eq hac_eq
    exact deriv_sound_aux d I
      (forall_mem_cons_of (by simpa using hab_eq.symm.trans hac_eq) hantEF) hantIF
  | .eqrepli _ hab ha d =>
    have hab_eq := hantEF _ hab
    have ha_sat := hantIF _ ha
    simp only [satisfiesEF_eq] at hab_eq
    simp only [satisfiesIF_def, Concept.interp_atom] at ha_sat
    exact deriv_sound_aux d I hantEF
      (forall_mem_cons_of (by simpa [hab_eq] using ha_sat) hantIF)
  | .eqreplii _ hab hF hrep d =>
    have hab_eq := hantEF _ hab
    simp only [satisfiesEF_eq] at hab_eq
    have hF'_sat := (SatisfiesEF_replaceAtomicEF cfg.ddrSchema I hab_eq hrep).mp (hantEF _ hF)
    exact deriv_sound_aux d I (forall_mem_cons_of hF'_sat hantEF) hantIF
  | .ineql _ d =>
    have hineq := hantEF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesEF_ineq] at hineq
    rcases deriv_sound_aux d I (forall_mem_tail hantEF) hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · exact (hineq (by simpa using hsat)).elim
      · exact .inr ⟨F, hF, hsat⟩
  | .ineqr _ (a := a) (b := b) d =>
    by_cases heq : I.interpInd a = I.interpInd b
    · rcases deriv_sound_aux d I (forall_mem_cons_of (by simpa using heq) hantEF) hantIF with
        ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, hX, hsat⟩
      · exact .inr ⟨F, Multiset.mem_cons_of_mem hF, hsat⟩
    · exact .inr ⟨.ineq a b, Multiset.mem_cons_self _ _, by simpa using heq⟩
  | .rnegl _ d =>
    have hneg := hantEF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesEF_negRole] at hneg
    rcases deriv_sound_aux d I (forall_mem_tail hantEF) hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · exact (hneg (by simpa using hsat)).elim
      · exact .inr ⟨F, hF, hsat⟩
  | .rnegr _ (r := r) (a := a) (b := b) d =>
    by_cases hrol : (I.interpInd a, I.interpInd b) ∈ Role.interp I r
    · rcases deriv_sound_aux d I (forall_mem_cons_of (by simpa using hrol) hantEF) hantIF with
        ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
      · exact .inl ⟨X, hX, hsat⟩
      · exact .inr ⟨F, Multiset.mem_cons_of_mem hF, hsat⟩
    · exact .inr ⟨.negRole r a b, Multiset.mem_cons_self _ _, by simpa using hrol⟩
  | .univl _ d => exact deriv_sound_aux d I (forall_mem_cons_of (by simp) hantEF) hantIF
  | .univr _ h => exact .inr ⟨_, h, by simp⟩
  | .selfl _ d =>
    have hself := hantIF _ (Multiset.mem_cons_self _ _)
    simp only [satisfiesIF_def, Concept.interp_self, Set.mem_ofPred_eq] at hself
    exact deriv_sound_aux d I (forall_mem_cons_of (by simpa using hself) hantEF)
      (forall_mem_tail hantIF)
  | .selfr _ d =>
    rcases deriv_sound_aux d I hantEF hantIF with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
    · exact .inl ⟨X, Multiset.mem_cons_of_mem hX, hsat⟩
    · rcases Multiset.mem_cons.mp hF with rfl | hF
      · simp only [satisfiesEF_role] at hsat
        exact .inl ⟨_, Multiset.mem_cons_self _ _, by simpa using hsat⟩
      · exact .inr ⟨F, hF, hsat⟩

/-- Corollary of `functClosureRule` stated directly in terms of the canonical `functSchema`. -/
theorem functClosureRule_schema {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] {cfg : CalcSpec RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {rel : RelSym} {r : Role RName} {a : Ind}
    (hsch : cfg.ddrSchema rel = some functSchema)
    (hrra : .rra rel [r] ∈ R) (hr : .role r a a ∈ R)
    (h : Derivable cfg ⟨.eq a a ::ₘ R, S, P, Q⟩) :
    Derivable cfg ⟨R, S, P, Q⟩ := by
  rw [functSchema_def] at hsch
  exact functClosureRule hsch hrra hr h

/-- Every `G3ALC*` derivation produces a semantically valid sequent relative to `cfg.ddrSchema`
(`body-2.tex`, forward direction of `thm:G3ALC*-sound-complete`). -/
theorem deriv_sound {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] {cfg : CalcSpec RelSym} {s : Sequent CName RName Ind RelSym}
    (d : Deriv cfg s) (I : Interpretation.{u₁, u₂, u₃, u₅} CName RName Ind) :
    SatisfiesSequent cfg.ddrSchema I s := by
  rw [satisfiesSequent_iff]
  rintro ⟨hantEF, hantIF⟩
  exact deriv_sound_aux d I hantEF hantIF

/-- Every derivable sequent in `G3ALC*` is semantically valid (`thm:G3ALC*-sound-complete`). -/
theorem derivable_sound {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] {cfg : CalcSpec RelSym} {s : Sequent CName RName Ind RelSym}
    (h : Derivable cfg s) : ValidSequent cfg.ddrSchema s := by
  rw [derivable_def] at h
  rcases h with ⟨d⟩
  rw [validSequent_def]
  intro I
  exact deriv_sound d I

/-- Every height-boundedly derivable sequent in `G3ALC*` is semantically valid. -/
theorem derivableLe_sound {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] {cfg : CalcSpec RelSym} {h : ℕ} {s : Sequent CName RName Ind RelSym}
    (hd : DerivableLe cfg h s) : ValidSequent cfg.ddrSchema s :=
  derivable_sound hd.toDerivable

section NonVacuity

/-- Relation symbols for the full-extension calculus profile with all six canonical RRAs. -/
inductive DemoRel : Type
  | trans | refl | irr | asy | disj | funct
  deriving DecidableEq

/-- Calculus specification enabling all 11 optional extensions and all six canonical RRAs. -/
@[expose] def allExtCalcSpec : CalcSpec DemoRel where
  hasComp := true
  hasCRIA := true
  hasNom := true
  hasInv := true
  hasUnqualNum := true
  hasQualNum := true
  hasEq := true
  hasIneq := true
  hasNegRole := true
  hasUniv := true
  hasSelf := true
  ddrSchema
    | .trans => some transSchema
    | .refl => some reflSchema
    | .irr => some irrSchema
    | .asy => some asySchema
    | .disj => some disjSchema
    | .funct => some functSchema

/-- `allExtCalcSpec` satisfies every side condition of `CalcSpec.IsWellFormed`. -/
theorem allExtCalcSpec_isWellFormed : allExtCalcSpec.IsWellFormed where
  nom_eq _ := rfl
  ineq_eq _ := rfl
  unqualNum_eq _ := rfl
  qualNum_eq _ := rfl
  ddr_eq _ _ _ _ := rfl

/-- Non-trivial 2-element interpretation on `Bool` (`false ≠ true`) witnessing all six canonical
RRA schemata and the demonstration sequents. -/
@[expose] def demoInterp : Interpretation String String String where
  dom := Bool
  nonempty := ⟨false⟩
  interpC
    | "A" => {true}
    | _ => Set.univ
  interpR
    | "order" => {p | p.1 = false ∨ p.2 = true}
    | "step" => {(false, true)}
    | "back" => {(true, false)}
    | _ => ∅
  interpInd
    | "a" => false
    | "b" => true
    | "c" => true
    | _ => false

/-- The domain of `demoInterp` has two distinct elements. -/
theorem demoInterp_dom_nontrivial : (false : demoInterp.dom) ≠ true :=
  Bool.false_ne_true

/-- `demoInterp` models `Trans("order")`. -/
theorem demoInterp_models_trans :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp
      (.rra (CName := String) (Ind := String) .trans [.atom "order"]) := by
  simp only [satisfiesEF_rra, allExtCalcSpec, transSchema_satisfies_iff]
  refine ⟨rfl, ?_⟩
  simp only [Role.interp_atom]
  change ∀ a b c : Bool,
    (a, b) ∈ ({p : Bool × Bool | p.1 = false ∨ p.2 = true}) →
    (b, c) ∈ ({p : Bool × Bool | p.1 = false ∨ p.2 = true}) →
    (a, c) ∈ ({p : Bool × Bool | p.1 = false ∨ p.2 = true})
  intro a b c hab hbc
  simp only [Set.mem_ofPred_eq] at hab hbc ⊢
  cases a <;> cases b <;> cases c <;> simp_all

/-- `demoInterp` models `Ref("order")`. -/
theorem demoInterp_models_refl :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp
      (.rra (CName := String) (Ind := String) .refl [.atom "order"]) := by
  simp only [satisfiesEF_rra, allExtCalcSpec, reflSchema_satisfies_iff]
  refine ⟨rfl, ?_⟩
  simp only [Role.interp_atom]
  change ∀ a : Bool, (a, a) ∈ ({p : Bool × Bool | p.1 = false ∨ p.2 = true})
  intro a
  simp only [Set.mem_ofPred_eq]
  cases a <;> simp

/-- `demoInterp` models `Irr("step")`. -/
theorem demoInterp_models_irr :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp
      (.rra (CName := String) (Ind := String) .irr [.atom "step"]) := by
  simp only [satisfiesEF_rra, allExtCalcSpec, irrSchema_satisfies_iff]
  refine ⟨rfl, ?_⟩
  simp only [Role.interp_atom]
  change ∀ a : Bool, (a, a) ∉ ({(false, true)} : Set (Bool × Bool))
  intro a
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  cases a <;> simp

/-- `demoInterp` models `Asy("step")`. -/
theorem demoInterp_models_asy :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp
      (.rra (CName := String) (Ind := String) .asy [.atom "step"]) := by
  simp only [satisfiesEF_rra, allExtCalcSpec, asySchema_satisfies_iff]
  refine ⟨rfl, ?_⟩
  simp only [Role.interp_atom]
  change ∀ a b : Bool,
    (a, b) ∈ ({(false, true)} : Set (Bool × Bool)) →
    (b, a) ∉ ({(false, true)} : Set (Bool × Bool))
  intro a b hab
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab ⊢
  cases a <;> cases b <;> simp_all

/-- `demoInterp` models `Dis("step", "back")`. -/
theorem demoInterp_models_disj :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp
      (.rra (CName := String) (Ind := String) .disj [.atom "step", .atom "back"]) := by
  simp only [satisfiesEF_rra, allExtCalcSpec, disjSchema_satisfies_iff]
  refine ⟨rfl, ?_⟩
  simp only [Role.interp_atom]
  change ({(false, true)} : Set (Bool × Bool)) ∩ {(true, false)} = ∅
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    Set.mem_empty_iff_false, iff_false, not_and]
  cases x <;> cases y <;> simp

/-- `demoInterp` models `Fun("step")`. -/
theorem demoInterp_models_funct :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp
      (.rra (CName := String) (Ind := String) .funct [.atom "step"]) := by
  simp only [satisfiesEF_rra, allExtCalcSpec, functSchema_satisfies_iff]
  refine ⟨rfl, ?_⟩
  simp only [Role.interp_atom]
  change ∀ a b c : Bool,
    (a, b) ∈ ({(false, true)} : Set (Bool × Bool)) →
    (a, c) ∈ ({(false, true)} : Set (Bool × Bool)) → b = c
  intro a b c hab hac
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab hac
  rw [hab.2, hac.2]

/-- Sequent derivation of `Trans("order"), "order"("a", "b"), "order"("b", "c") ⊢ "order"("a", "c")`
in `allExtCalcSpec` via `Deriv.ddrl` and `Deriv.idrRole`. -/
theorem demoTransDeriv :
    Derivable allExtCalcSpec
      ⟨{.rra .trans [.atom "order"],
        .role (.atom "order") "a" "b",
        .role (.atom "order") "b" "c"},
       (0 : Multiset (IntFormula String String String)),
       (0 : Multiset (IntFormula String String String)),
       {.role (.atom "order") "a" "c"}⟩ := by
  rw [derivable_def]
  let sch : DDRSchema :=
    { roleArity := 1
      varCount := 3
      ant := [.role 0 0 1, .role 0 1 2]
      con := [.role 0 0 2] }
  let f : Fin sch.varCount → String
    | ⟨0, _⟩ => "a"
    | ⟨1, _⟩ => "b"
    | ⟨2, _⟩ => "c"
  have hsch : allExtCalcSpec.ddrSchema .trans = some sch := by
    simp only [allExtCalcSpec, transSchema_def, sch]
  refine ⟨Deriv.ddrl (cfg := allExtCalcSpec) (rel := .trans) (roles := [.atom "order"])
    (sch := sch) (f := f) hsch rfl (Multiset.mem_cons_self _ _) ?_ ?_⟩
  · intro x hx
    simp only [sch, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only [DDAtom.evalSyntax_role, List.getD_eq_getElem?_getD, Fin.val_zero,
        List.getElem?_cons_zero, Option.getD_some, f]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    · simp only [DDAtom.evalSyntax_role, List.getD_eq_getElem?_getD, Fin.val_zero,
        List.getElem?_cons_zero, Option.getD_some, f]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  · intro i
    have hi : i.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2)
    cases i with
    | mk n hn =>
      cases hi
      simp only [sch, Fin.getElem_fin, List.getElem_cons_zero, DDAtom.evalSyntax_role,
        List.getD_eq_getElem?_getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some, f]
      exact Deriv.idrRole (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)

/-- Soundness of `demoTransDeriv` yields semantic validity of the transitivity sequent. -/
theorem demoTransDeriv_valid :
    ValidSequent allExtCalcSpec.ddrSchema
      ⟨{.rra .trans [.atom "order"],
        .role (.atom "order") "a" "b",
        .role (.atom "order") "b" "c"},
       (0 : Multiset (IntFormula String String String)),
       (0 : Multiset (IntFormula String String String)),
       {.role (.atom "order") "a" "c"}⟩ :=
  derivable_sound demoTransDeriv

/-- Antecedents of `demoTransDeriv` are jointly satisfied in the 2-element model `demoInterp`,
and `demoTransDeriv_valid` yields `"order"("a", "c")` in `demoInterp`. -/
theorem demoInterp_trans_jointly_inhabited_and_sound :
    (∀ F ∈ ({.rra .trans [.atom "order"],
        .role (.atom "order") "a" "b",
        .role (.atom "order") "b" "c"} :
        Multiset (ExtFormula String String String DemoRel)),
        SatisfiesEF allExtCalcSpec.ddrSchema demoInterp F) ∧
      SatisfiesEF allExtCalcSpec.ddrSchema demoInterp (.role (.atom "order") "a" "c") := by
  have hant : ∀ F ∈ ({.rra .trans [.atom "order"],
      .role (.atom "order") "a" "b",
      .role (.atom "order") "b" "c"} :
      Multiset (ExtFormula String String String DemoRel)),
      SatisfiesEF allExtCalcSpec.ddrSchema demoInterp F := by
    intro F hF
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl
    · exact demoInterp_models_trans
    · simp [demoInterp]
    · simp [demoInterp]
  refine ⟨hant, ?_⟩
  have hsat := (satisfiesSequent_iff _ _ _).mp
    (demoTransDeriv_valid.satisfies demoInterp) ⟨hant, by simp⟩
  rcases hsat with ⟨_, hmem, _⟩ | ⟨F, hF, hsat⟩
  · simp at hmem
  · simp only [Multiset.mem_singleton] at hF
    subst hF
    exact hsat

/-- Sequent derivation of `"A" ⊑ "B", "a" : ∃ "step". "A" ⊢ "a" : ∃ "step". "B"`
in `allExtCalcSpec`. -/
theorem demoGCIExDeriv :
    Derivable allExtCalcSpec
      ⟨{.gci (.atom "A") (.atom "B")},
       {⟨"a", .ex (.atom "step") (.atom "A")⟩},
       {⟨"a", .ex (.atom "step") (.atom "B")⟩},
       (0 : Multiset _)⟩ := by
  rw [derivable_def]
  refine ⟨Deriv.exl (b := "d") (by simp [mem_indsSequent_iff]) ?_⟩
  refine Deriv.exr (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) ?_
  refine Deriv.gcil (a := "d") (A := .atom "A") (B := .atom "B")
    (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) ?_ ?_
  · exact Deriv.idc (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
  · exact Deriv.idc (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)

/-- Soundness of `demoGCIExDeriv` yields semantic validity of the existential-GCI sequent. -/
theorem demoGCIExDeriv_valid :
    ValidSequent allExtCalcSpec.ddrSchema
      ⟨{.gci (.atom "A") (.atom "B")},
       {⟨"a", .ex (.atom "step") (.atom "A")⟩},
       {⟨"a", .ex (.atom "step") (.atom "B")⟩},
       (0 : Multiset _)⟩ :=
  derivable_sound demoGCIExDeriv

/-- Antecedents of `demoGCIExDeriv` are jointly satisfied in `demoInterp`, and
`demoGCIExDeriv_valid` yields `"a" : ∃ "step". "B"` in `demoInterp`. -/
theorem demoInterp_gciEx_jointly_inhabited_and_sound :
    SatisfiesEF allExtCalcSpec.ddrSchema demoInterp (.gci (.atom "A") (.atom "B")) ∧
      SatisfiesIF demoInterp ⟨"a", .ex (.atom "step") (.atom "A")⟩ ∧
      SatisfiesIF demoInterp ⟨"a", .ex (.atom "step") (.atom "B")⟩ := by
  have hgci : SatisfiesEF allExtCalcSpec.ddrSchema demoInterp (.gci (.atom "A") (.atom "B")) := by
    simp [demoInterp]
  have hexA : SatisfiesIF demoInterp ⟨"a", .ex (.atom "step") (.atom "A")⟩ := by
    simp only [satisfiesIF_def, Concept.interp_ex, Role.interp_atom, Concept.interp_atom,
      Set.mem_ofPred_eq, demoInterp, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨true, ⟨trivial, rfl⟩, rfl⟩
  have hsat := (satisfiesSequent_iff _ _ _).mp
    (demoGCIExDeriv_valid.satisfies demoInterp)
    ⟨by simpa using hgci, by simpa using hexA⟩
  rcases hsat with ⟨X, hX, hXsat⟩ | ⟨_, hmem, _⟩
  · simp only [Multiset.mem_singleton] at hX
    subst hX
    exact ⟨hgci, hexA, hXsat⟩
  · simp at hmem

end NonVacuity

end

end Papers.arxiv_2206_09020
