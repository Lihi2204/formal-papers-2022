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

public import Papers.arxiv_2209_04837.StratifiedHorn
public import Papers.arxiv_2209_04837.DatalogSeparation

/-!
# Proposition 5, Corollary 6, and Main Theorem 3

This module completes Section 4 of Feng and Zhao (`arXiv:2209.04837`):

* **Proposition 5**: `SO-HORN_∞ ≡ S-DATALOG`, `SO-HORN*_∞ ≡ S-DATALOG*`, and
  `SO-HORN^r_∞ ≡ S-DATALOG^r` on all structures over any relational-and-constant vocabulary.
* **Corollary 6**: `SO-HORN_∞ ≡ SO-HORN*_∞ ≡ FO(BFP)` on all structures over any
  relational-and-constant vocabulary.
* **Theorem 3**: On all finite structures over any relational-and-constant vocabulary,
  `SO-HORN ⊂ SO-HORN* ⊂ SO-HORN^r` and `SO-HORN^r ≡ SO-HORN^{*r} ≡ SO-HORN^r_∞ ≡ FO(LFP)`.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

section Prop5Back

/-! #### Backward Direction: `S-DATALOG / S-DATALOG^r → SO-HORN_∞ / SO-HORN^r_∞` -/

private def termToBase {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} {α : Type} :
    (addRels L ar).Term α → L.Term α
  | .var x => .var x
  | .func f ts => .func f (fun i => termToBase (ts i))

private lemma realize_termToBase {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} {α : Type}
    {M : Type w} [inst : L.Structure M] (R : RelInterp ar M) (t : (addRels L ar).Term α)
    (v : α → M) :
    @Term.realize L M inst α v (termToBase t) =
      @Term.realize (addRels L ar) M (@addRelsStruct L n ar M inst R) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    let _ : (addRels L ar).Structure M := @addRelsStruct L n ar M inst R
    change funMap f (fun i => @Term.realize L M inst α v (termToBase (ts i))) =
      funMap f (fun i => @Term.realize (addRels L ar) M (@addRelsStruct L n ar M inst R) α v (ts i))
    congr 1; funext i; exact ih i

private def splitLitsForStratum {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
    (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i)) (level : ℕ) {vars₁ vars₂ : ℕ} :
    List (Literal (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂)) →
      List (Literal L₁ (Fin vars₁ ⊕ Fin vars₂)) × StratGuardList L₁ (level + 1) vars₁ vars₂
  | [] => ([], .nil)
  | ⟨pos, .equal t₁ t₂⟩ :: ls =>
      let res := splitLitsForStratum P Θ level ls
      (⟨pos, .equal (termToBase t₁) (termToBase t₂)⟩ :: res.1, res.2)
  | ⟨pos, .rel (.inl r) args⟩ :: ls =>
      let res := splitLitsForStratum P Θ level ls
      (⟨pos, .rel r (fun j => termToBase (args j))⟩ :: res.1, res.2)
  | ⟨pos, .rel (.inr ⟨⟨i, hi⟩⟩) args⟩ :: ls =>
      let res := splitLitsForStratum P Θ level ls
      let g : StratGuard L₁ (level + 1) vars₁ vars₂ :=
        .mk pos ⟨0, Nat.succ_pos level⟩ (P.arity i)
          (SOHornStratFormula.ofSOHorn (Θ i))
          (fun j => termToBase (args (Fin.cast hi j)))
      (res.1, .cons g res.2)

private lemma realize_splitLitsForStratum {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
    (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))
    (hΘ : ∀ (i : Fin P.numIDB) (M : Type w) [L₁.Structure M] (a : Fin (P.arity i) → M),
      (Θ i).Realize a ↔ ¬ (DatalogFormula.mk P i rfl).Realize a)
    (level : ℕ) {vars₁ vars₂ : ℕ}
    (ls : List (Literal (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂)))
    (M : Type w) [inst : L₁.Structure M] (v : Fin vars₁ ⊕ Fin vars₂ → M) :
    let res := splitLitsForStratum P Θ level ls
    ((∀ l ∈ res.1, @Literal.Realize L₁ (Fin vars₁ ⊕ Fin vars₂) M inst l v) ∧
      StratGuard.ListHolds res.2 v) ↔
      ∀ l ∈ ls, @Literal.Realize (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂) M
        (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) l v := by
  induction ls with
  | nil =>
    simp [splitLitsForStratum, StratGuard.ListHolds]
  | cons l ls ihls =>
    rcases l with ⟨pos, atom⟩
    cases atom with
    | equal t₁ t₂ =>
      simp only [splitLitsForStratum, List.mem_cons, forall_eq_or_imp]
      have ht₁ := realize_termToBase (P.lfp M) t₁ v
      have ht₂ := realize_termToBase (P.lfp M) t₂ v
      have hlit : @Literal.Realize L₁ (Fin vars₁ ⊕ Fin vars₂) M inst
          ⟨pos, .equal (termToBase t₁) (termToBase t₂)⟩ v ↔
          @Literal.Realize (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂) M
            (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) ⟨pos, .equal t₁ t₂⟩ v := by
        cases pos <;> simp [Literal.realize_mk, AtomFormula.realize_equal, ht₁, ht₂]
      exact ⟨fun ⟨⟨h1a, h1b⟩, h2⟩ => ⟨hlit.1 h1a, ihls.1 ⟨h1b, h2⟩⟩,
        fun ⟨h1, h2⟩ => ⟨⟨hlit.2 h1, (ihls.2 h2).1⟩, (ihls.2 h2).2⟩⟩
    | rel rs args =>
      cases rs with
      | inl r =>
        simp only [splitLitsForStratum, List.mem_cons, forall_eq_or_imp]
        have hRel : @RelMap L₁ M inst _ r
              (fun j => @Term.realize L₁ M inst (Fin vars₁ ⊕ Fin vars₂)
                v (termToBase (args j))) ↔
            @RelMap (addRels L₁ P.arity) M (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _
              (.inl r) (fun j => @Term.realize (addRels L₁ P.arity) M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) (Fin vars₁ ⊕ Fin vars₂)
                v (args j)) := by
          rw [show (fun j => @Term.realize L₁ M inst (Fin vars₁ ⊕ Fin vars₂)
              v (termToBase (args j))) =
              fun j => @Term.realize (addRels L₁ P.arity) M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) (Fin vars₁ ⊕ Fin vars₂)
                v (args j) from
              funext fun j => realize_termToBase (P.lfp M) (args j) v]
          rfl
        have hlit : @Literal.Realize L₁ (Fin vars₁ ⊕ Fin vars₂) M inst
            ⟨pos, .rel r (fun j => termToBase (args j))⟩ v ↔
            @Literal.Realize (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂) M
              (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) ⟨pos, .rel (.inl r) args⟩ v := by
          cases pos <;> simp only [Literal.realize_mk, ite_true, Bool.false_eq_true, ite_false]
          · exact not_congr ((@AtomFormula.realize_rel L₁ _ M inst _ r _ v).trans
              (hRel.trans (@AtomFormula.realize_rel (addRels L₁ P.arity) _ M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ (.inl r) args v).symm))
          · exact (@AtomFormula.realize_rel L₁ _ M inst _ r _ v).trans
              (hRel.trans (@AtomFormula.realize_rel (addRels L₁ P.arity) _ M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ (.inl r) args v).symm)
        exact ⟨fun ⟨⟨h1a, h1b⟩, h2⟩ => ⟨hlit.1 h1a, ihls.1 ⟨h1b, h2⟩⟩,
          fun ⟨h1, h2⟩ => ⟨⟨hlit.2 h1, (ihls.2 h2).1⟩, (ihls.2 h2).2⟩⟩
      | inr ii =>
        rcases ii with ⟨⟨i, hi⟩⟩
        simp only [splitLitsForStratum, StratGuard.ListHolds, List.mem_cons, forall_eq_or_imp]
        have hG : StratGuard.Holds
            (.mk pos ⟨0, Nat.succ_pos level⟩ (P.arity i) (SOHornStratFormula.ofSOHorn (Θ i))
              (fun j => termToBase (args (Fin.cast hi j)))) v ↔
            @Literal.Realize (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂) M
              (@addRelsStruct L₁ _ P.arity M inst (P.lfp M))
              ⟨pos, .rel (.inr ⟨⟨i, hi⟩⟩) args⟩ v := by
          have htup : (fun j => @Term.realize L₁ M inst (Fin vars₁ ⊕ Fin vars₂)
              v (termToBase (args (Fin.cast hi j)))) =
              (fun j => @Term.realize (addRels L₁ P.arity) M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) (Fin vars₁ ⊕ Fin vars₂)
                v (args j)) ∘ Fin.cast hi := by
            funext j
            exact realize_termToBase (P.lfp M) (args (Fin.cast hi j)) v
          have hRel : @RelMap (addRels L₁ P.arity) M
              (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _
              (.inr ⟨⟨i, hi⟩⟩)
              (fun j => @Term.realize (addRels L₁ P.arity) M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) (Fin vars₁ ⊕ Fin vars₂)
                v (args j)) ↔
              (DatalogFormula.mk P i rfl).Realize
                (fun j => @Term.realize L₁ M inst (Fin vars₁ ⊕ Fin vars₂)
                  v (termToBase (args (Fin.cast hi j)))) := by
            rw [htup]; rfl
          have hSO : (SOHornStratFormula.ofSOHorn (Θ i)).Realize
              (fun j => @Term.realize L₁ M inst (Fin vars₁ ⊕ Fin vars₂)
                v (termToBase (args (Fin.cast hi j)))) ↔
              ¬ @RelMap (addRels L₁ P.arity) M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _
                (.inr ⟨⟨i, hi⟩⟩)
                (fun j => @Term.realize (addRels L₁ P.arity) M
                  (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) (Fin vars₁ ⊕ Fin vars₂)
                  v (args j)) := by
            rw [SOHornStratFormula.realize_ofSOHorn, hΘ i M, hRel]
          cases pos with
          | true =>
            simp only [StratGuard.Holds, Literal.realize_mk, ite_true]
            exact ((not_congr hSO).trans not_not).trans
              (@AtomFormula.realize_rel (addRels L₁ P.arity) _ M
                (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ (.inr ⟨⟨i, hi⟩⟩) args v).symm
          | false =>
            simp only [StratGuard.Holds, Literal.realize_mk, Bool.false_eq_true, ite_false]
            exact hSO.trans (not_congr (@AtomFormula.realize_rel (addRels L₁ P.arity) _ M
              (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ (.inr ⟨⟨i, hi⟩⟩) args v)).symm
        constructor
        · rintro ⟨h1, hg, hgs⟩
          exact ⟨hG.1 hg, (ihls).1 ⟨h1, hgs⟩⟩
        · rintro ⟨hl, hls⟩
          exact ⟨(ihls.2 hls).1, hG.2 hl, (ihls.2 hls).2⟩

section ElimStratum

private def stratGuardListAppend {L : Language.{u, v}} {level vars₁ vars₂ : ℕ} :
    StratGuardList L level vars₁ vars₂ → StratGuardList L level vars₁ vars₂ →
      StratGuardList L level vars₁ vars₂
  | .nil, gs₂ => gs₂
  | .cons g gs₁, gs₂ => .cons g (stratGuardListAppend gs₁ gs₂)

variable {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
  (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))

mutual
  private def elimStratumFormula :
    {level free : ℕ} → SOHornStratFormula (addRels L₁ P.arity) level free →
      SOHornStratFormula L₁ (level + 1) free
  | _, _, .mk ar quant clauses => .mk ar quant (elimStratumClauses clauses)

private def elimStratumClauses {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    StratClauseList (addRels L₁ P.arity) level arity free →
      StratClauseList L₁ (level + 1) arity free
  | .nil => .nil
  | .cons C cs => .cons (elimStratumClause C) (elimStratumClauses cs)

private def elimStratumClause {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    StratHornClause (addRels L₁ P.arity) level arity free →
      StratHornClause L₁ (level + 1) arity free
  | .mk width body lits _ stratGuards head =>
      let split := splitLitsForStratum P Θ level lits
      .mk width
        (body.map fun α => ⟨α.bound, α.rel, fun j => termToBase (α.args j)⟩)
        split.1
        []
        (stratGuardListAppend split.2 (elimStratumGuards stratGuards))
        (head.map fun h => ⟨h.rel, fun j => termToBase (h.args j)⟩)

private def elimStratumGuards {level vars₁ vars₂ : ℕ} :
    StratGuardList (addRels L₁ P.arity) level vars₁ vars₂ →
      StratGuardList L₁ (level + 1) vars₁ vars₂
  | .nil => .nil
  | .cons g gs => .cons (elimStratumGuard g) (elimStratumGuards gs)

private def elimStratumGuard {level vars₁ vars₂ : ℕ} :
    StratGuard (addRels L₁ P.arity) level vars₁ vars₂ → StratGuard L₁ (level + 1) vars₁ vars₂
  | .mk neg subLevel ar sub args =>
      .mk neg ⟨subLevel.val + 1, Nat.succ_lt_succ subLevel.isLt⟩ ar
        (elimStratumFormula sub) (fun j => termToBase (args j))

end

private lemma listIsStratHornStar_append {L : Language.{u, v}} {level vars₁ vars₂ : ℕ} :
    (gs₁ gs₂ : StratGuardList L level vars₁ vars₂) →
    (StratGuard.ListIsStratHornStar (stratGuardListAppend gs₁ gs₂) ↔
      StratGuard.ListIsStratHornStar gs₁ ∧ StratGuard.ListIsStratHornStar gs₂)
  | .nil, _ => by simp [stratGuardListAppend, StratGuard.ListIsStratHornStar]
  | .cons g gs₁, gs₂ => by
      simp [stratGuardListAppend, StratGuard.ListIsStratHornStar,
        listIsStratHornStar_append gs₁ gs₂, and_assoc]

private lemma listIsStratHornR_append {L : Language.{u, v}} {level vars₁ vars₂ : ℕ} :
    (gs₁ gs₂ : StratGuardList L level vars₁ vars₂) →
    (StratGuard.ListIsStratHornR (stratGuardListAppend gs₁ gs₂) ↔
      StratGuard.ListIsStratHornR gs₁ ∧ StratGuard.ListIsStratHornR gs₂)
  | .nil, _ => by simp [stratGuardListAppend, StratGuard.ListIsStratHornR]
  | .cons g gs₁, gs₂ => by
      simp [stratGuardListAppend, StratGuard.ListIsStratHornR,
        listIsStratHornR_append gs₁ gs₂, and_assoc]

private lemma listGuardsHolds_append {L : Language.{u, v}} {level vars₁ vars₂ : ℕ}
    {M : Type w} [L.Structure M] :
    (gs₁ gs₂ : StratGuardList L level vars₁ vars₂) → (v : Fin vars₁ ⊕ Fin vars₂ → M) →
    (StratGuard.ListHolds (stratGuardListAppend gs₁ gs₂) v ↔
      StratGuard.ListHolds gs₁ v ∧ StratGuard.ListHolds gs₂ v)
  | .nil, _, _ => by simp [stratGuardListAppend, StratGuard.ListHolds]
  | .cons g gs₁, gs₂, v => by
      simp [stratGuardListAppend, StratGuard.ListHolds, listGuardsHolds_append gs₁ gs₂ v, and_assoc]

private lemma splitLits_isStratHornStar {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
    (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))
    (hΘ : ∀ i, (Θ i).IsHornStar) (level : ℕ) {vars₁ vars₂ : ℕ}
    (ls : List (Literal (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂))) :
    StratGuard.ListIsStratHornStar (splitLitsForStratum P Θ level ls).2 := by
  induction ls with
  | nil => trivial
  | cons l ls ih =>
    rcases l with ⟨pos, atom⟩
    cases atom with
    | equal _ _ => exact ih
    | rel rs args =>
      cases rs with
      | inl _ => exact ih
      | inr ii =>
        rcases ii with ⟨⟨i, hi⟩⟩
        exact ⟨SOHornStratFormula.isStratHornStar_ofSOHorn (hΘ i), ih⟩

private lemma splitLits_isStratHornR {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
    (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))
    (hΘ : ∀ i, (Θ i).IsHornR) (level : ℕ) {vars₁ vars₂ : ℕ}
    (ls : List (Literal (addRels L₁ P.arity) (Fin vars₁ ⊕ Fin vars₂))) :
    StratGuard.ListIsStratHornR (splitLitsForStratum P Θ level ls).2 := by
  induction ls with
  | nil => trivial
  | cons l ls ih =>
    rcases l with ⟨pos, atom⟩
    cases atom with
    | equal _ _ => exact ih
    | rel rs args =>
      cases rs with
      | inl _ => exact ih
      | inr ii =>
        rcases ii with ⟨⟨i, hi⟩⟩
        exact ⟨SOHornStratFormula.isStratHornR_ofSOHorn (hΘ i), ih⟩

end ElimStratum

section ElimStratumProps

variable {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
  (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))

mutual
  private theorem isStratHornStar_elimStratumFormula (hΘ : ∀ i, (Θ i).IsHornStar) :
    {level free : ℕ} → (Φ : SOHornStratFormula (addRels L₁ P.arity) level free) →
      Φ.IsStratHornStar → (elimStratumFormula P Θ Φ).IsStratHornStar
  | _, _, .mk _ _ cs, h => isStratHornStar_elimStratumClauses hΘ cs h

private theorem isStratHornStar_elimStratumClauses (hΘ : ∀ i, (Θ i).IsHornStar)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (cs : StratClauseList (addRels L₁ P.arity) level arity free) →
      StratHornClause.ListIsStratHornStar cs →
      StratHornClause.ListIsStratHornStar (elimStratumClauses P Θ cs)
  | .nil, _ => trivial
  | .cons C cs, ⟨hC, hcs⟩ =>
      ⟨isStratHornStar_elimStratumClause hΘ C hC, isStratHornStar_elimStratumClauses hΘ cs hcs⟩

private theorem isStratHornStar_elimStratumClause (hΘ : ∀ i, (Θ i).IsHornStar)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (C : StratHornClause (addRels L₁ P.arity) level arity free) →
      C.IsStratHornStar → (elimStratumClause P Θ C).IsStratHornStar
  | .mk _ body lits _ gs _, h => by
      dsimp only [StratHornClause.IsStratHornStar] at h ⊢
      refine ⟨fun α' hα' => ?_, ?_⟩
      · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
        exact h.1 α hα
      · rw [listIsStratHornStar_append]
        exact ⟨splitLits_isStratHornStar P Θ hΘ _ lits,
               isStratHornStar_elimStratumGuards hΘ gs h.2⟩

private theorem isStratHornStar_elimStratumGuards (hΘ : ∀ i, (Θ i).IsHornStar)
    {level vars₁ vars₂ : ℕ} :
    (gs : StratGuardList (addRels L₁ P.arity) level vars₁ vars₂) →
      StratGuard.ListIsStratHornStar gs →
      StratGuard.ListIsStratHornStar (elimStratumGuards P Θ gs)
  | .nil, _ => trivial
  | .cons g gs, ⟨hg, hgs⟩ =>
      ⟨isStratHornStar_elimStratumGuard hΘ g hg, isStratHornStar_elimStratumGuards hΘ gs hgs⟩

private theorem isStratHornStar_elimStratumGuard (hΘ : ∀ i, (Θ i).IsHornStar)
    {level vars₁ vars₂ : ℕ} :
    (g : StratGuard (addRels L₁ P.arity) level vars₁ vars₂) →
      g.IsStratHornStar → (elimStratumGuard P Θ g).IsStratHornStar
  | .mk _ _ _ sub _, h => isStratHornStar_elimStratumFormula hΘ sub h

end

section ElimStratumR

variable {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
  (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))

mutual
  private theorem isStratHornR_elimStratumFormula (hΘ : ∀ i, (Θ i).IsHornR) :
    {level free : ℕ} → (Φ : SOHornStratFormula (addRels L₁ P.arity) level free) →
      Φ.IsStratHornR → (elimStratumFormula P Θ Φ).IsStratHornR
  | _, _, .mk _ _ cs, h => isStratHornR_elimStratumClauses hΘ cs h

private theorem isStratHornR_elimStratumClauses (hΘ : ∀ i, (Θ i).IsHornR)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (cs : StratClauseList (addRels L₁ P.arity) level arity free) →
      StratHornClause.ListIsStratHornR cs →
      StratHornClause.ListIsStratHornR (elimStratumClauses P Θ cs)
  | .nil, _ => trivial
  | .cons C cs, ⟨hC, hcs⟩ =>
      ⟨isStratHornR_elimStratumClause hΘ C hC, isStratHornR_elimStratumClauses hΘ cs hcs⟩

private theorem isStratHornR_elimStratumClause (hΘ : ∀ i, (Θ i).IsHornR)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (C : StratHornClause (addRels L₁ P.arity) level arity free) →
      C.IsStratHornR → (elimStratumClause P Θ C).IsStratHornR
  | .mk _ _ lits _ gs _, h => by
      dsimp only [StratHornClause.IsStratHornR] at h ⊢
      refine ⟨rfl, ?_⟩
      rw [listIsStratHornR_append]
      exact ⟨splitLits_isStratHornR P Θ hΘ _ lits, isStratHornR_elimStratumGuards hΘ gs h.2⟩

private theorem isStratHornR_elimStratumGuards (hΘ : ∀ i, (Θ i).IsHornR)
    {level vars₁ vars₂ : ℕ} :
    (gs : StratGuardList (addRels L₁ P.arity) level vars₁ vars₂) →
      StratGuard.ListIsStratHornR gs →
      StratGuard.ListIsStratHornR (elimStratumGuards P Θ gs)
  | .nil, _ => trivial
  | .cons g gs, ⟨hg, hgs⟩ =>
      ⟨isStratHornR_elimStratumGuard hΘ g hg, isStratHornR_elimStratumGuards hΘ gs hgs⟩

private theorem isStratHornR_elimStratumGuard (hΘ : ∀ i, (Θ i).IsHornR)
    {level vars₁ vars₂ : ℕ} :
    (g : StratGuard (addRels L₁ P.arity) level vars₁ vars₂) →
      g.IsStratHornR → (elimStratumGuard P Θ g).IsStratHornR
  | .mk _ _ _ sub _, h => isStratHornR_elimStratumFormula hΘ sub h

end

section ElimStratumRealize

variable {L₁ : Language.{u, v}} (P : DatalogProgram L₁)
  (Θ : ∀ i : Fin P.numIDB, SOHornFormula L₁ (P.arity i))
  (M : Type w) [inst : L₁.Structure M]

mutual
  private theorem realize_elimStratumFormula
      (hΘ : ∀ (i : Fin P.numIDB) (M' : Type w) [L₁.Structure M'] (a : Fin (P.arity i) → M'),
        (Θ i).Realize a ↔ ¬ (DatalogFormula.mk P i rfl).Realize a) :
    {level free : ℕ} → (Φ : SOHornStratFormula (addRels L₁ P.arity) level free) →
      Φ.IsStratHornR → (a : Fin free → M) →
      @SOHornStratFormula.Realize L₁ M inst _ _ (elimStratumFormula P Θ Φ) a ↔
        @SOHornStratFormula.Realize (addRels L₁ P.arity) M
          (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ _ Φ a
  | _, _, .mk _ar quant cs, hR, a =>
      evalPrefix_congr (q := quant) fun R => realize_elimStratumClauses hΘ cs hR R a

private theorem realize_elimStratumClauses
    (hΘ : ∀ (i : Fin P.numIDB) (M' : Type w) [L₁.Structure M'] (a : Fin (P.arity i) → M'),
      (Θ i).Realize a ↔ ¬ (DatalogFormula.mk P i rfl).Realize a)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (cs : StratClauseList (addRels L₁ P.arity) level arity free) →
      StratHornClause.ListIsStratHornR cs →
      (R : RelInterp arity M) → (a : Fin free → M) →
      @StratHornClause.ListHolds L₁ M inst _ _ _ _ (elimStratumClauses P Θ cs) R a ↔
        @StratHornClause.ListHolds (addRels L₁ P.arity) M
          (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ _ _ _ cs R a
  | .nil, _, _, _ => Iff.rfl
  | .cons C cs, ⟨hC, hcs⟩, R, a =>
      and_congr (realize_elimStratumClause hΘ C hC R a) (realize_elimStratumClauses hΘ cs hcs R a)

private theorem realize_elimStratumClause
    (hΘ : ∀ (i : Fin P.numIDB) (M' : Type w) [L₁.Structure M'] (a : Fin (P.arity i) → M'),
      (Θ i).Realize a ↔ ¬ (DatalogFormula.mk P i rfl).Realize a)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (C : StratHornClause (addRels L₁ P.arity) level arity free) →
      C.IsStratHornR →
      (R : RelInterp arity M) → (a : Fin free → M) →
      @StratHornClause.Holds L₁ M inst _ _ _ _ (elimStratumClause P Θ C) R a ↔
        @StratHornClause.Holds (addRels L₁ P.arity) M
          (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ _ _ _ C R a
  | .mk width body lits foGuards gs head, hClR, R, a => by
      have hFo : foGuards = [] := hClR.1
      have hgs : StratGuard.ListIsStratHornR gs := hClR.2
      let inst' := @addRelsStruct L₁ _ P.arity M inst (P.lfp M)
      have hSplit := realize_splitLitsForStratum P Θ hΘ level lits M
      constructor
      · intro h x hB hL _ hG
        have hRes := h x
          (fun α' hα' u => by
            obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
            have h1 := hB α hα u
            rw [show (fun j => @Term.realize L₁ M inst _
                (Sum.elim (Sum.elim a x) u) (termToBase (α.args j))) =
                fun j => @Term.realize (addRels L₁ P.arity) M inst' _
                  (Sum.elim (Sum.elim a x) u) (α.args j) from
                funext fun j => realize_termToBase (P.lfp M) (α.args j) _]
            exact h1)
          ((hSplit _).2 hL).1
          (fun _ hφ => by simp at hφ)
          ((listGuardsHolds_append _ _ _).2
            ⟨((hSplit _).2 hL).2, (realize_elimStratumGuards hΘ gs hgs _).2 hG⟩)
        cases head with
        | none => exact hRes
        | some hd =>
          simp only [Option.map_some, Option.elim_some, RelAtom.holds_def] at hRes ⊢
          rw [show (fun j => @Term.realize L₁ M inst _
              (Sum.elim a x) (termToBase (hd.args j))) =
              fun j => @Term.realize (addRels L₁ P.arity) M inst' _
                (Sum.elim a x) (hd.args j) from
              funext fun j => realize_termToBase (P.lfp M) (hd.args j) _] at hRes
          exact hRes
      · intro h x hB hL _ hG
        rw [listGuardsHolds_append] at hG
        have hRes := h x
          (fun α hα u => by
            have h1 := hB _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
            rw [show (fun j => @Term.realize L₁ M inst _
                (Sum.elim (Sum.elim a x) u) (termToBase (α.args j))) =
                fun j => @Term.realize (addRels L₁ P.arity) M inst' _
                  (Sum.elim (Sum.elim a x) u) (α.args j) from
                funext fun j => realize_termToBase (P.lfp M) (α.args j) _] at h1
            exact h1)
          ((hSplit _).1 ⟨hL, hG.1⟩)
          (fun φ hφ => by rw [hFo] at hφ; simp at hφ)
          ((realize_elimStratumGuards hΘ gs hgs _).1 hG.2)
        cases head with
        | none => exact hRes
        | some hd =>
          simp only [Option.map_some, Option.elim_some, RelAtom.holds_def] at hRes ⊢
          rw [show (fun j => @Term.realize L₁ M inst _
              (Sum.elim a x) (termToBase (hd.args j))) =
              fun j => @Term.realize (addRels L₁ P.arity) M inst' _
                (Sum.elim a x) (hd.args j) from
              funext fun j => realize_termToBase (P.lfp M) (hd.args j) _]
          exact hRes

private theorem realize_elimStratumGuards
    (hΘ : ∀ (i : Fin P.numIDB) (M' : Type w) [L₁.Structure M'] (a : Fin (P.arity i) → M'),
      (Θ i).Realize a ↔ ¬ (DatalogFormula.mk P i rfl).Realize a)
    {level vars₁ vars₂ : ℕ} :
    (gs : StratGuardList (addRels L₁ P.arity) level vars₁ vars₂) →
      StratGuard.ListIsStratHornR gs → (v : Fin vars₁ ⊕ Fin vars₂ → M) →
      @StratGuard.ListHolds L₁ M inst _ _ _ (elimStratumGuards P Θ gs) v ↔
        @StratGuard.ListHolds (addRels L₁ P.arity) M
          (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ _ _ gs v
  | .nil, _, _ => Iff.rfl
  | .cons g gs, ⟨hg, hgs⟩, v =>
      and_congr (realize_elimStratumGuard hΘ g hg v) (realize_elimStratumGuards hΘ gs hgs v)

private theorem realize_elimStratumGuard
    (hΘ : ∀ (i : Fin P.numIDB) (M' : Type w) [L₁.Structure M'] (a : Fin (P.arity i) → M'),
      (Θ i).Realize a ↔ ¬ (DatalogFormula.mk P i rfl).Realize a)
    {level vars₁ vars₂ : ℕ} :
    (g : StratGuard (addRels L₁ P.arity) level vars₁ vars₂) →
      g.IsStratHornR → (v : Fin vars₁ ⊕ Fin vars₂ → M) →
      @StratGuard.Holds L₁ M inst _ _ _ (elimStratumGuard P Θ g) v ↔
        @StratGuard.Holds (addRels L₁ P.arity) M
          (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ _ _ g v
  | .mk neg subLevel ar sub args, hR, v => by
      dsimp only [elimStratumGuard, StratGuard.Holds]
      have htup : (fun j => @Term.realize L₁ M inst _ v (termToBase (args j))) =
          fun j => @Term.realize (addRels L₁ P.arity) M
            (@addRelsStruct L₁ _ P.arity M inst (P.lfp M)) _ v (args j) := by
        funext j; exact realize_termToBase (P.lfp M) (args j) v
      rw [htup, realize_elimStratumFormula hΘ sub hR]

end

end ElimStratumRealize

end ElimStratumR

end ElimStratumProps

private lemma elim_stratifiedProg {L L_out : Language.{u, v}} (SP : StratifiedProg L L_out)
    (hR : SP.IsSDatalogR) {level free : ℕ} (ψ : SOHornStratFormula L_out level free)
    (hψR : ψ.IsStratHornR) :
    ∃ (level' : ℕ) (Φ : SOHornStratFormula L level' free),
      Φ.IsStratHornR ∧
      (SP.IsSDatalog → ψ.IsStratHornStar → Φ.IsStratHornStar) ∧
      ∀ (M : Type w) [inst : L.Structure M] (a : Fin free → M),
        @SOHornStratFormula.Realize L M inst _ _ Φ a ↔
          @SOHornStratFormula.Realize L_out M (SP.eval M) _ _ ψ a := by
  induction SP generalizing level with
  | nil L =>
    exact ⟨level, ψ, hψR, fun _ hS => hS, fun M inst a => Iff.rfl⟩
  | @cons L₁ L_out P rest ih =>
    obtain ⟨level', Φ', hΦ'R, hΦ'S, hΦ'Real⟩ := ih hR.2 ψ hψR
    choose Θ _ hΘD hΘS hΘR hΘReal using
      fun i : Fin P.numIDB => prop4_datalog_to_soHorn.{u, v, w} (DatalogFormula.mk P i rfl)
    have hΘR' : ∀ i, (Θ i).IsHornR := fun i => hΘR i hR.1
    refine ⟨level' + 1, elimStratumFormula P Θ Φ',
      isStratHornR_elimStratumFormula P Θ hΘR' Φ' hΦ'R,
      fun hD hS => ?_, fun M inst a => ?_⟩
    · have hΘS' : ∀ i, (Θ i).IsHornStar := fun i => hΘS i (fun r hr => (hD.1 r hr).1)
      exact isStratHornStar_elimStratumFormula P Θ hΘS' Φ' (hΦ'S hD.2 hS)
    · rw [realize_elimStratumFormula P Θ M hΘReal Φ' hΦ'R a]
      let _ : (addRels L₁ P.arity).Structure M := @addRelsStruct L₁ _ P.arity M inst (P.lfp M)
      exact hΦ'Real M a

private def negateSOHorn {L : Language.{u, v}} {free : ℕ} (Ψ : SOHornFormula L free) :
    SOHornStratFormula L 1 free :=
  .mk Fin.elim0 Fin.elim0
    (.cons (.mk 0 [] [] []
      (.cons (.mk false ⟨0, Nat.zero_lt_one⟩ free (SOHornStratFormula.ofSOHorn Ψ)
        (fun j => .var (.inl j))) .nil)
      none) .nil)

private lemma sdatalogR_to_soHornInf {L : Language.{u, v}} {free : ℕ}
    (F : StratifiedFormula L free) (hR : F.IsSDatalogR) :
    ∃ (level : ℕ) (Φ : SOHornStratFormula L level free),
      Φ.IsStratHornR ∧
      (F.IsSDatalog → Φ.IsStratHornStar) ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ F.Realize a := by
  obtain ⟨Ψ, _, hΨD, _, hΨR, hΨReal⟩ := prop4_datalog_to_soHorn.{u, v, w} F.final
  let ψ : SOHornStratFormula F.midLang 1 free := negateSOHorn Ψ
  have hψR : ψ.IsStratHornR :=
    ⟨⟨rfl, ⟨SOHornStratFormula.isStratHornR_ofSOHorn (hΨR hR.2), trivial⟩⟩, trivial⟩
  have hψS : F.IsSDatalog → ψ.IsStratHornStar := fun hD =>
    ⟨⟨fun _ h => by simp at h,
      ⟨SOHornStratFormula.isStratHornStar_ofSOHorn (hΨD hD.2).isHornStar, trivial⟩⟩, trivial⟩
  have hψReal : ∀ (M : Type w) [F.midLang.Structure M] (a : Fin free → M),
      ψ.Realize a ↔ F.final.Realize a := by
    intro M _ a
    simp only [ψ, negateSOHorn, SOHornStratFormula.Realize, evalPrefix_zero]
    simp only [StratHornClause.ListHolds, StratHornClause.Holds, StratGuard.ListHolds,
      StratGuard.Holds, SOHornStratFormula.realize_ofSOHorn, Option.elim_none,
      Bool.false_eq_true, ↓reduceIte, and_true]
    have htup : ∀ x : Fin 0 → M, (fun j : Fin free =>
        (Term.var (Sum.inl j : Fin free ⊕ Fin 0) : F.midLang.Term (Fin free ⊕ Fin 0)).realize
          (Sum.elim a x)) = a := fun _ => funext fun _ => rfl
    constructor
    · intro h
      by_contra hnot
      apply h Fin.elim0 (fun _ hα => by simp at hα) (fun _ hl => by simp at hl)
        (fun _ hφ => by simp at hφ)
      rw [htup Fin.elim0, hΨReal M a]
      exact hnot
    · intro h x _ _ _ hg
      rw [htup x, hΨReal M a] at hg
      exact hg h
  obtain ⟨level', Φ, hΦR, hΦS, hΦReal⟩ := elim_stratifiedProg F.prefixProg hR.1 ψ hψR
  refine ⟨level', Φ, hΦR, fun hD => hΦS hD.1 (hψS hD), fun M inst a => ?_⟩
  let _ : F.midLang.Structure M := F.prefixProg.eval M
  exact (hΦReal M a).trans (hψReal M a)

private lemma isSDatalog_to_isSDatalogR {L₁ L₂ : Language.{u, v}} :
    {SP : StratifiedProg L₁ L₂} → SP.IsSDatalog → SP.IsSDatalogR
  | .nil _, _ => trivial
  | .cons _ _, h => ⟨fun r hr => (h.1 r hr).2, isSDatalog_to_isSDatalogR h.2⟩

/-- **Proposition 5** (`revisedhorn.tex:1147-1152`):
On all structures over any relational-and-constant vocabulary:
1. `SO-HORN_∞ ≡ S-DATALOG`,
2. `SO-HORN*_∞ ≡ S-DATALOG*`,
3. `SO-HORN^r_∞ ≡ S-DATALOG^r`. -/
theorem prop5_soHornInf_equiv_sdatalog {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} :
    ((∀ {level : ℕ} (Φ : SOHornStratFormula L level free), Φ.IsStratHorn →
      ∃ F : StratifiedFormula L free, F.IsSDatalog ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ Φ.Realize a) ∧
     (∀ (F : StratifiedFormula L free), F.IsSDatalog →
      ∃ (level : ℕ) (Φ : SOHornStratFormula L level free), Φ.IsStratHorn ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ F.Realize a)) ∧
    ((∀ {level : ℕ} (Φ : SOHornStratFormula L level free), Φ.IsStratHornStar →
      ∃ F : StratifiedFormula L free, F.IsSDatalogStar ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ Φ.Realize a) ∧
     (∀ (F : StratifiedFormula L free), F.IsSDatalogStar →
      ∃ (level : ℕ) (Φ : SOHornStratFormula L level free), Φ.IsStratHornStar ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ F.Realize a)) ∧
    ((∀ {level : ℕ} (Φ : SOHornStratFormula L level free), Φ.IsStratHornR →
      ∃ F : StratifiedFormula L free, F.IsSDatalogR ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ Φ.Realize a) ∧
     (∀ (F : StratifiedFormula L free), F.IsSDatalogR →
      ∃ (level : ℕ) (Φ : SOHornStratFormula L level free), Φ.IsStratHornR ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ F.Realize a)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro level Φ hH
    obtain ⟨F, hFD, _, _, hEq⟩ := soHornStrat_to_sdatalog level Φ
    exact ⟨F, hFD hH, hEq⟩
  · intro F hD
    have hR : F.IsSDatalogR := ⟨isSDatalog_to_isSDatalogR hD.1, fun r hr => (hD.2 r hr).2⟩
    obtain ⟨level, Φ, hR', hS', hEq⟩ := sdatalogR_to_soHornInf F hR
    exact ⟨level, Φ, ⟨hS' hD, hR'⟩, hEq⟩
  · intro level Φ hS
    obtain ⟨F, _, hFS, _, hEq⟩ := soHornStrat_to_sdatalog level Φ
    exact ⟨F, hFS hS, hEq⟩
  · intro F hS
    obtain ⟨F', hFD', hEqF'⟩ := prop3_sdatalog_equiv_sdatalogStar.{u, v, w} F hS
    have hD'R : F'.IsSDatalogR := ⟨isSDatalog_to_isSDatalogR hFD'.1, fun r hr => (hFD'.2 r hr).2⟩
    obtain ⟨level, Φ, _, hS', hEqΦ⟩ := sdatalogR_to_soHornInf F' hD'R
    exact ⟨level, Φ, hS' hFD', fun M _ a => (hEqΦ M a).trans (hEqF' M a)⟩
  · intro level Φ hR
    obtain ⟨F, _, _, hFR, hEq⟩ := soHornStrat_to_sdatalog level Φ
    exact ⟨F, hFR hR, hEq⟩
  · intro F hR
    obtain ⟨level, Φ, hΦR, _, hEq⟩ := sdatalogR_to_soHornInf F hR
    exact ⟨level, Φ, hΦR, hEq⟩

end Prop5Back

section Cor6AndThm3

/-! ### Corollary 6: `SO-HORN_∞ ≡ SO-HORN*_∞ ≡ FO(BFP)` -/

/-- **Corollary 6** (`revisedhorn.tex:1154-1156`):
On all structures over any relational-and-constant vocabulary, `SO-HORN_∞`, `SO-HORN*_∞`, and
`FO(BFP)` have the exact same expressive power. -/
theorem cor6_soHornInf_equiv_foBFP {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} :
    (∀ {level : ℕ} (Φ : SOHornStratFormula L level free), Φ.IsStratHorn →
      ∃ φ : BFPFormula L free,
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), φ.Realize a ↔ Φ.Realize a) ∧
    (∀ {level : ℕ} (Φ : SOHornStratFormula L level free), Φ.IsStratHornStar →
      ∃ φ : BFPFormula L free,
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), φ.Realize a ↔ Φ.Realize a) ∧
    (∀ φ : BFPFormula L free,
      ∃ (level : ℕ) (Φ : SOHornStratFormula L level free), Φ.IsStratHorn ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ φ.Realize a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro level Φ hH
    obtain ⟨F, hFD, hEqF⟩ := (prop5_soHornInf_equiv_sdatalog.{u, v, w}).1.1 Φ hH
    obtain ⟨φ, hEqφ⟩ := (sdatalog_equiv_foBFP.{u, v, w}).1 F hFD
    exact ⟨φ, fun M _ a => (hEqφ M a).trans (hEqF M a)⟩
  · intro level Φ hS
    obtain ⟨F, hFS, hEqF⟩ := (prop5_soHornInf_equiv_sdatalog.{u, v, w}).2.1.1 Φ hS
    obtain ⟨F', hFD', hEqF'⟩ := prop3_sdatalog_equiv_sdatalogStar.{u, v, w} F hFS
    obtain ⟨φ, hEqφ⟩ := (sdatalog_equiv_foBFP.{u, v, w}).1 F' hFD'
    exact ⟨φ, fun M _ a => (hEqφ M a).trans ((hEqF' M a).trans (hEqF M a))⟩
  · intro φ
    obtain ⟨F, hFD, hEqF⟩ := (sdatalog_equiv_foBFP.{u, v, w}).2 φ
    obtain ⟨level, Φ, hH, hEqΦ⟩ := (prop5_soHornInf_equiv_sdatalog.{u, v, w}).1.2 F hFD
    exact ⟨level, Φ, hH, fun M _ a => (hEqΦ M a).trans (hEqF M a)⟩

/-! ### Theorem 3: Expressive Power Hierarchy on Finite Structures -/

/-- On finite directed graphs, there exists an existential `SO-HORN^r` sentence that is not
equivalent to any `SO-HORN*` formula (witnessed by negating the separating `DATALOG^r` sentence
from `cor3_datalogStar_ssubset_datalogR`). -/
theorem soHornStar_ssubset_soHornR_witness :
    ∃ Φ : SOHornFormula digraphLang 0, Φ.IsExistential ∧ Φ.IsHornR ∧
      ¬ ∃ Ψ : SOHornFormula digraphLang 0, Ψ.IsHornStar ∧
        ∀ (M : Type) [digraphLang.Structure M] [Finite M] (a : Fin 0 → M),
          Ψ.Realize a ↔ Φ.Realize a := by
  obtain ⟨F, hFR, hNoStar⟩ := cor3_datalogStar_ssubset_datalogR.2
  obtain ⟨Φ, hEx, _, _, hΦR, hEqΦ⟩ := prop4_datalog_to_soHorn.{0, 0, 0} F
  refine ⟨Φ, hEx, hΦR hFR, ?_⟩
  rintro ⟨Ψ, hStar, hEqΨ⟩
  obtain ⟨G, _, hGS, _, hGEq⟩ := (prop4_soHorn_equiv_neg_datalog.{0, 0, 0}).1 Ψ
  apply hNoStar
  refine ⟨G, hGS hStar, fun M _ _ a => ?_⟩
  rw [hGEq M a, hEqΨ M a, hEqΦ M a, not_not]

private def lfpNeg {L : Language.{u, v}} {Γ : List ℕ} {α : Type*}
    (φ : LFP.Formula L Γ α) : LFP.Formula L Γ α :=
  ⟨.neg φ.val, φ.property⟩

private lemma lfpNeg_realize {L : Language.{u, v}} {Γ : List ℕ} {α : Type*}
    {M : Type w} [L.Structure M] (φ : LFP.Formula L Γ α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (lfpNeg φ).Realize ρ v ↔ ¬ φ.Realize ρ v := Iff.rfl

/-- **Theorem 3** (`revisedhorn.tex:1164-1174`):
On finite structures over any relational-and-constant vocabulary:
1. `SO-HORN ⊂ SO-HORN*` (`soHorn_ssubset_soHornStar`),
2. `SO-HORN* ⊂ SO-HORN^r` (`soHornStar_ssubset_soHornR_witness`),
3. `SO-HORN^r ≡ SO-HORN^{*r}`,
4. `SO-HORN^r ≡ SO-HORN^r_∞`,
5. `SO-HORN^r ≡ FO(LFP)`. -/
theorem thm3_main_expressiveness :
    -- (1) SO-HORN ⊂ SO-HORN*
    ((∀ {L : Language.{0, 0}} {free : ℕ}
        (Q : ∀ (M : Type) [L.Structure M] [Finite M], (Fin free → M) → Prop),
        SOHornFormula.DefinableBy SOHornFormula.IsHorn Q →
          SOHornFormula.DefinableBy SOHornFormula.IsHornStar Q) ∧
      (∃ Φ : SOHornFormula unaryLang 0, Φ.IsHornStar ∧
        ¬ ∃ Ψ : SOHornFormula unaryLang 0, Ψ.IsHorn ∧
          ∀ (M : Type) [unaryLang.Structure M] [Finite M] (a : Fin 0 → M),
            Ψ.Realize a ↔ Φ.Realize a)) ∧
    -- (2) SO-HORN* ⊂ SO-HORN^r
    ((∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} (Φ : SOHornFormula L free),
        Φ.IsHornStar → ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornR ∧
          ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a) ∧
      (∃ Φ : SOHornFormula digraphLang 0, Φ.IsHornR ∧
        ¬ ∃ Ψ : SOHornFormula digraphLang 0, Ψ.IsHornStar ∧
          ∀ (M : Type) [digraphLang.Structure M] [Finite M] (a : Fin 0 → M),
            Ψ.Realize a ↔ Φ.Realize a)) ∧
    -- (3) SO-HORN^r ≡ SO-HORN^{*r}
    (∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} (Φ : SOHornFormula L free),
      ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornR ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a) ∧
    -- (4) SO-HORN^r ≡ SO-HORN^r_∞ on finite structures
    ((∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} (Φ : SOHornFormula L free),
        Φ.IsHornR → ∃ (level : ℕ) (Ψ : SOHornStratFormula L level free), Ψ.IsStratHornR ∧
          ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a) ∧
     (∀ {L : Language.{u, v}} [IsRelOrConst L] {level free : ℕ}
        (Ψ : SOHornStratFormula L level free), Ψ.IsStratHornR →
        ∃ Φ : SOHornFormula L free, Φ.IsExistential ∧ Φ.IsHornR ∧
          ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
            Φ.Realize a ↔ Ψ.Realize a)) ∧
    -- (5) SO-HORN^r ≡ FO(LFP) on finite structures
    ((∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} (Φ : SOHornFormula L free),
        Φ.IsHornR → ∃ φ : LFP.Formula L [] (Fin free),
          ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
            φ.Realize Operator.RelEnv.empty a ↔ Φ.Realize a) ∧
     (∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} (φ : LFP.Formula L [] (Fin free)),
        ∃ Φ : SOHornFormula L free, Φ.IsExistential ∧ Φ.IsHornR ∧
          ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
            Φ.Realize a ↔ φ.Realize Operator.RelEnv.empty a)) := by
  have hR_to_LFP : ∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ}
      (Φ : SOHornFormula L free), Φ.IsHornR →
      ∃ φ : LFP.Formula L [] (Fin free),
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
          φ.Realize Operator.RelEnv.empty a ↔ Φ.Realize a := by
    intro L _ free Φ _
    obtain ⟨F, _, _, _, hEqF⟩ := (prop4_soHorn_equiv_neg_datalog.{u, v, w}).1 Φ
    obtain ⟨φF, hEqφ⟩ := sdatalogR_to_foLFP.{u, v, w} (StratifiedFormula.ofDatalog F)
    refine ⟨lfpNeg φF, fun M _ a => ?_⟩
    rw [lfpNeg_realize, hEqφ M a, StratifiedFormula.realize_ofDatalog, hEqF M a, not_not]
  have hLFP_to_R : ∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ}
      (φ : LFP.Formula L [] (Fin free)),
      ∃ Φ : SOHornFormula L free, Φ.IsExistential ∧ Φ.IsHornR ∧
        ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
          Φ.Realize a ↔ φ.Realize Operator.RelEnv.empty a := by
    intro L _ free φ
    obtain ⟨D, hDR, hEqD⟩ := foLFP_to_datalogR.{u, v, w} (lfpNeg φ)
    obtain ⟨Φ, hEx, _, _, hΦR, hEqΦ⟩ := (prop4_soHorn_equiv_neg_datalog.{u, v, w}).2 D
    refine ⟨Φ, hEx, hΦR hDR, fun M _ _ a => ?_⟩
    rw [hEqΦ M a, hEqD M a, lfpNeg_realize, not_not]
  refine ⟨soHorn_ssubset_soHornStar, ?_, ?_, ⟨?_, ?_⟩, ⟨hR_to_LFP, hLFP_to_R⟩⟩
  · obtain ⟨Φ, _, hΦR, hNo⟩ := soHornStar_ssubset_soHornR_witness
    exact ⟨fun Φ hS => (cor5_soHornStar_subset_soHornR_equiv_soHornStarR.{u, v, w}).1 Φ hS,
      Φ, hΦR, hNo⟩
  · exact fun Φ => (cor5_soHornStar_subset_soHornR_equiv_soHornStarR.{u, v, w}).2 Φ
  · intro L _ free Φ hR
    exact ⟨0, SOHornStratFormula.ofSOHorn Φ, SOHornStratFormula.isStratHornR_ofSOHorn hR,
      fun M _ a => SOHornStratFormula.realize_ofSOHorn Φ a⟩
  · intro L _ level free Ψ hR
    obtain ⟨F, _, hEqF⟩ := (prop5_soHornInf_equiv_sdatalog.{u, v, w}).2.2.1 Ψ hR
    obtain ⟨φ, hEqφ⟩ := sdatalogR_to_foLFP.{u, v, w} F
    obtain ⟨Φ, hEx, hΦR, hEqΦ⟩ := hLFP_to_R φ
    exact ⟨Φ, hEx, hΦR, fun M _ _ a => (hEqΦ M a).trans ((hEqφ M a).trans (hEqF M a))⟩

end Cor6AndThm3

end Papers.arxiv_2209_04837
