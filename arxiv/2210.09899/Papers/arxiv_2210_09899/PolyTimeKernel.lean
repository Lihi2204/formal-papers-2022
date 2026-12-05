module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.PolyTimeReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Soundness and Multi-Tape Polynomial-Time Complexity of Bounded-Degree Kernelization

This module completes the iterated soundness and deterministic multi-tape Turing machine
polynomial-time complexity proofs (`Turing.MultiTapeTM.ComputableInPolyTime`) for:

* `PaperLib.SimpleGraph.peelIntervalRankingList` (executable interval-peeling ranking for
  Lemma , `fopathwidth.tex:864–872`);
* `initRankedState` (polynomial-time normalization into a `RankedState` with `2 * bound` ranks);
* `reduceDegreeStep` (single polynomial-time degree-reduction contraction for Lemma
  , `fopathwidth.tex:1490–1501`);
* `kernelizeFromBags` and `kernelizePathwidth` (iterated polynomial-time reduction of any graph
  of pathwidth at most `p` to an `FO_q`-equivalent graph of maximum degree at most
  `kernelDegreeBound (approxBagBound p) q`, `fopathwidth.tex:1620–1632`).
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open PaperLib Cslib.Complexity Turing.MultiTapeTM FirstOrder Language Cslib.Logic.FO

/-! ### Soundness of `kernelizeFromBags` and `kernelizePathwidth` -/

private lemma degree_le_mul_bagCount_of_ranked {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {ℓ r : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin r}
    (hR : IsRankedPathDecomp G X ρ) (x : V) [Fintype (G.neighborSet x)] :
    G.degree x ≤ r * bagCount X x := by
  have hdeg_eq : G.degree x = (G.neighborFinset x).card := rfl
  classical
  let _ := Fintype.ofFinite V
  let B : Finset (Fin ℓ) := Finset.univ.filter fun b ↦ x ∈ X b
  let S (b : Fin ℓ) : Finset V := Finset.univ.filter fun y ↦ y ∈ X b
  have hsub : G.neighborFinset x ⊆ B.biUnion S := fun y hy ↦ by
    obtain ⟨b, hxb, hyb⟩ := hR.isPathDecomp.exists_bag_of_adj ((G.mem_neighborFinset x y).mp hy)
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyb⟩⟩
  have hS_le (b : Fin ℓ) : (S b).card ≤ r := by
    calc (S b).card ≤ (Finset.univ : Finset (Fin r)).card :=
          Finset.card_le_card_of_injOn ρ (fun _ _ ↦ Finset.mem_univ _) fun u hu w hw ↦
            hR.bag_injOn b (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
      _ = r := Finset.card_fin r
  have hB_eq : bagCount X x = B.card := by
    rw [bagCount_eq_ncard, ← Set.ncard_coe_finset B]; congr 1; ext b; simp [B]
  calc G.degree x = (G.neighborFinset x).card := hdeg_eq
    _ ≤ (B.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (S b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, r := Finset.sum_le_sum fun b _ ↦ hS_le b
    _ = B.card * r := by simp
    _ = r * bagCount X x := by rw [hB_eq, Nat.mul_comm]

/-- Soundness of `kernelizeFromBags`: given a valid path decomposition `bags` of `G` with bag size
at most `bound` (`1 ≤ bound`) and any parameter `q : ℕ`, `G' = kernelizeFromBags bound G bags q`
satisfies the exact same first-order sentences of quantifier rank at most `q` as `G` and has
maximum degree at most `kernelDegreeBound bound q`. -/
theorem kernelizeFromBags_spec {bound : ℕ} (hb : 1 ≤ bound) {G : Graph} {bags : List (List ℕ)}
    (hval : isValidBagsBool G bound G.distinctVertices bags = true) (q : ℕ) :
    let G' := kernelizeFromBags bound G bags q
    (∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
      (modelsSentence G.induced φ ↔ modelsSentence G'.induced φ)) ∧
    (∀ x : {u // u ∈ G'.vertices}, G'.induced.degree x ≤ kernelDegreeBound bound q) := by
  intro G'; let r := 2 * bound; have hr : 1 ≤ r := by omega
  obtain ⟨hv₀, ⟨iso₀⟩⟩ := initRankedState_valid hb hval
  set st₀ := initRankedState bound G bags
  have hiter : ∀ m : ℕ,
      let stm := (fun st ↦ reduceDegreeStep r st q)^[m] st₀
      stm.Valid r hr G.distinctVertices ∧
      (∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
        (modelsSentence st₀.toGraph.induced φ ↔ modelsSentence stm.toGraph.induced φ)) ∧
      (stm.verts.length + m ≤ st₀.verts.length ∨ (reduceDegreeStep r stm q = stm ∧
        ∀ x : {u // u ∈ stm.toGraph.vertices},
          bagCount stm.bagSet x ≤ 3 * r * pathwidthDelta r q r)) := by
    intro m; induction m with
    | zero => exact ⟨hv₀, fun _ _ ↦ Iff.rfl, Or.inl (by simp)⟩
    | succ m ih =>
      dsimp only; rw [Function.iterate_succ_apply']
      set stm := (fun st ↦ reduceDegreeStep r st q)^[m] st₀
      obtain ⟨hvm, hfom, hprog⟩ := ih
      rcases hprog with hlen | ⟨hfix, hprev⟩
      · obtain ⟨hvn, hfon, hstep⟩ := reduceDegreeStep_spec hr hvm q
        refine ⟨hvn, fun φ hφ ↦ (hfom φ hφ).trans (hfon φ hφ), ?_⟩
        rcases hstep with hlt | ⟨heq, hdone⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by rw [heq]; exact heq, by rw [heq]; exact hdone⟩
      · rw [hfix]; exact ⟨hvm, hfom, Or.inr ⟨hfix, hprev⟩⟩
  obtain ⟨hvf, hfof, hdone⟩ := hiter st₀.verts.length
  set stf := (fun st ↦ reduceDegreeStep r st q)^[st₀.verts.length] st₀
  have hG' : G' = stf.toGraph := rfl; rw [hG']
  have hiso₀ (φ : Language.graph.Sentence) :
      modelsSentence G.induced φ ↔ modelsSentence st₀.toGraph.induced φ := by
    rw [modelsSentence_iff_models, modelsSentence_iff_models]
    exact models_iff_of_isTerminalIso iso₀ (fun i ↦ Fin.elim0 i) φ
  refine ⟨fun φ hφ ↦ (hiso₀ φ).trans (hfof φ hφ), fun x ↦ ?_⟩
  rcases hdone with hzero | ⟨_, hbc⟩
  · have hnil : stf.verts = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact False.elim (by have := x.2; change x.val ∈ stf.verts at this; simp [hnil] at this)
  · calc stf.toGraph.induced.degree x
        ≤ r * bagCount stf.bagSet x := degree_le_mul_bagCount_of_ranked hvf.isNormalized.isRanked x
      _ ≤ r * (3 * r * pathwidthDelta r q r) := Nat.mul_le_mul_left r (hbc x)
      _ = kernelDegreeBound bound q := by
          change r * (3 * r * pathwidthDelta r q r) =
            3 * (2 * bound) ^ 2 * pathwidthDelta (2 * bound) q (2 * bound)
          dsimp [r]; ring

/-- Quantifier-count specialization of `kernelizeFromBags_spec`. -/
theorem kernelizeFromBags_spec_quantifierCount {bound : ℕ} (hb : 1 ≤ bound) {G : Graph}
    {bags : List (List ℕ)} (hval : isValidBagsBool G bound G.distinctVertices bags = true)
    (q : ℕ) : let G' := kernelizeFromBags bound G bags q
    (∀ φ : Language.graph.Sentence, quantifierCount φ ≤ q →
      (modelsSentence G.induced φ ↔ modelsSentence G'.induced φ)) ∧
    (∀ x : {u // u ∈ G'.vertices}, G'.induced.degree x ≤ kernelDegreeBound bound q) :=
  let ⟨hfo, hdeg⟩ := kernelizeFromBags_spec hb hval q
  ⟨fun φ hφ ↦ hfo φ ((quantifierRank_le_quantifierCount φ).trans hφ), hdeg⟩

/-- Soundness of `kernelizePathwidth` (`fopathwidth.tex:1620–1632`): for every graph `G` with
`G.induced.pathwidth ≤ p` and every `q : ℕ`, `G' = kernelizePathwidth p G q` satisfies the exact
same first-order sentences of quantifier rank at most `q` as `G` and has maximum degree at most
`kernelDegreeBound (approxBagBound p) q` (an elementary function of `q`). -/
theorem kernelizePathwidth_spec (p : ℕ) {G : Graph} (hpw : G.induced.pathwidth ≤ p) (q : ℕ) :
    let G' := kernelizePathwidth p G q
    (∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
      (modelsSentence G.induced φ ↔ modelsSentence G'.induced φ)) ∧
    (∀ x : {u // u ∈ G'.vertices},
      G'.induced.degree x ≤ kernelDegreeBound (approxBagBound p) q) :=
  kernelizeFromBags_spec ((Nat.le_add_left 1 p).trans (succ_le_approxBagBound p))
    (isValidBagsBool_approxPathDecomp p G (_root_.SimpleGraph.pathwidth_le_iff.mp hpw)) q

/-! ### Polynomial-time computability on multi-tape Turing machines -/

section PolyTime

open ComputableInPolyTime

attribute [local fun_prop] encRankedState_verts_polyTime encRankedState_edges_polyTime
  encRankedState_bags_polyTime encRankedState_ranks_polyTime encRankedState_mk_polyTime

@[local fun_prop]
private theorem elem_polyTime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    [BEq α] [LawfulBEq α] {list : γ → List α} {value : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hvalue : ComputableInPolyTime value encIn encA) :
    ComputableInPolyTime (fun x ↦ (list x).elem (value x)) encIn encBool :=
  contains hlist hvalue

private def curry2 {γ α β : Type} (f : γ × α → β) (x : γ) : α → β := fun a ↦ f (x, a)

private theorem curry2_eq {γ α β : Type} (f : γ × α → β) (x : γ) :
    curry2 f x = fun a ↦ f (x, a) := rfl

private lemma eta2 {γ α β : Type} {encG : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : γ × α → β}
    (h : ComputableInPolyTime f (encPair encG encA) encB) :
    ComputableInPolyTime (fun p : γ × α ↦ curry2 f p.1 p.2) (encPair encG encA) encB :=
  h.of_enc_eq fun _ ↦ rfl

private lemma opt_cases {α : Type} (o : Option α) : o = none ∨ ∃ a, o = some a := by
  cases o <;> [exact .inl rfl; exact .inr ⟨_, rfl⟩]

private abbrev CanonEdgeIn : Type := ((Graph × List ℕ) × ℕ) × ℕ
private abbrev BlockMapIn : Type := (((RankedState × ℕ) × ℕ) × ℕ) × ℕ
private abbrev BlockIsoIn : Type := (((((RankedState × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
private abbrev SpliceIn : Type := (((RankedState × List ℕ) × ℕ) × ℕ) × ℕ
private abbrev GreedyIn : Type := ((((((RankedState × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
private abbrev GreedyStepIn : Type := (GreedyIn × List ℕ) × ℕ
private abbrev UncutIn : Type := ((RankedState × ℕ) × ℕ) × ℕ

/-- Unary pair encoding for interval lists `List (ℕ × ℕ)`. -/
abbrev encUIntervals : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)

private lemma mem_encList_unary_le {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

private lemma length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    have ha := h a List.mem_cons_self
    have hr := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem computableInPolyTime_pickByCmp (cmp : (ℕ × ℕ) → (ℕ × ℕ) → Prop)
    [∀ a b, Decidable (cmp a b)]
    (hcmp : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ decide (cmp p.1 p.2))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encBool) :
    ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦
        if x.2.isEmpty then 0
        else x.2.tail.foldl (fun b j ↦
          if cmp (x.1.getD b (0, 0)) (x.1.getD j (0, 0)) then j else b) (x.2.headD 0))
      (encPair encUIntervals (encList encUnary)) encUnary := by
  let encIn := encPair encUIntervals (encList encUnary)
  let encQ := encPair (encPair encUIntervals encUnary) encUnary
  have hivs := fst encUIntervals (encList encUnary)
  have hrem := snd encUIntervals (encList encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦
        if cmp (q.1.1.getD q.1.2 (0, 0)) (q.1.1.getD q.2 (0, 0)) then q.2 else q.1.2)
      encQ encUnary := by
    have hqI : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1) encQ encUIntervals :=
      by fun_prop
    have hqb : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      by fun_prop
    have hqj : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      by fun_prop
    exact ((hcmp.comp ((listGetDWithInput hqI hqb (0, 0)).prod
      (listGetDWithInput hqI hqj (0, 0)))).ite' hqj hqb).of_enc_eq fun _ ↦ by simp
  have hfold : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦ x.2.tail.foldl
        (fun b j ↦ if cmp (x.1.getD b (0, 0)) (x.1.getD j (0, 0)) then j else b) (x.2.headD 0))
      encIn encUnary := by
    refine foldlWith (step := fun ivs b j ↦
        if cmp (ivs.getD b (0, 0)) (ivs.getD j (0, 0)) then j else b)
      hivs ((listTail encUnary).comp hrem) (listHeadDWithInput hrem (const 0))
      hstep hrem.polyBounded_length fun x _ _ ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    have hmem : ∀ (l : List ℕ) (b : ℕ), b ≤ (encList encUnary x.2).length → (∀ j ∈ l, j ∈ x.2) →
        l.foldl (fun b j ↦ if cmp (x.1.getD b (0, 0)) (x.1.getD j (0, 0)) then j else b) b ≤
          (encList encUnary x.2).length := by
      intro l; induction l with
      | nil => intro _ hb _; exact hb
      | cons j ls ih =>
        intro b hb hl; simp only [List.foldl_cons]
        refine ih _
          (by split_ifs <;> [exact mem_encList_unary_le (hl j List.mem_cons_self); exact hb])
          fun k hk ↦ hl k (List.mem_cons_of_mem _ hk)
    refine hmem _ _ ?_ fun j hj ↦ List.mem_of_mem_tail (List.mem_of_mem_take hj)
    rcases x.2 with _ | ⟨a, as⟩
    · simp
    · exact mem_encList_unary_le List.mem_cons_self
  exact ((listIsEmpty' encUnary).comp hrem).ite' (const 0) hfold

private theorem computableInPolyTime_pickMaxRight :
    ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦ PaperLib.SimpleGraph.pickMaxRight x.1 x.2)
      (encPair encUIntervals (encList encUnary)) encUnary := by
  let eP := encPair encUnary encUnary
  refine (computableInPolyTime_pickByCmp (fun a b ↦ a.2 < b.2)
    (unary_lt' ((snd encUnary encUnary).comp (fst eP eP))
      ((snd encUnary encUnary).comp (snd eP eP)))).of_enc_eq fun x ↦ ?_
  rcases x with ⟨ivs, _ | ⟨a, as⟩⟩ <;> rfl

private theorem computableInPolyTime_pickMinLeft :
    ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦ PaperLib.SimpleGraph.pickMinLeft x.1 x.2)
      (encPair encUIntervals (encList encUnary)) encUnary := by
  let eP := encPair encUnary encUnary
  refine (computableInPolyTime_pickByCmp (fun a b ↦ b.1 < a.1)
    (unary_lt' ((fst encUnary encUnary).comp (snd eP eP))
      ((fst encUnary encUnary).comp (fst eP eP)))).of_enc_eq fun x ↦ ?_
  rcases x with ⟨ivs, _ | ⟨a, as⟩⟩ <;> rfl

private theorem computableInPolyTime_peelChainStep :
    ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦
        PaperLib.SimpleGraph.peelChainStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUIntervals (encList encUnary)) (encPair (encList encUnary) encUnary))
      (encPair (encList encUnary) encUnary) := by
  let encPar := encPair encUIntervals (encList encUnary)
  let encSt := encPair (encList encUnary) encUnary
  let encQ := encPair encPar encSt
  have hqI : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦ q.1.1)
      encQ encUIntervals := by fun_prop
  have hqR0 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦ q.1.2)
      encQ (encList encUnary) := by fun_prop
  have hqc : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦ q.2.1)
      encQ (encList encUnary) := by fun_prop
  have hql : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦ q.2.2)
      encQ encUnary := by fun_prop
  have htL := (snd encUnary encUnary).comp (listGetDWithInput hqI hql (0, 0))
  have hR := filterWithInput hqR0 <| eta2 <| unary_lt' (htL.comp (fst encQ encUnary))
    ((snd encUnary encUnary).comp
      (listGetDWithInput (hqI.comp (fst encQ encUnary)) (snd encQ encUnary) (0, 0)))
  have hRov := filterWithInput hR <| eta2 <| unary_le'
    ((fst encUnary encUnary).comp
      (listGetDWithInput (hqI.comp (fst encQ encUnary)) (snd encQ encUnary) (0, 0)))
    (htL.comp (fst encQ encUnary))
  have hnx := ((listIsEmpty' encUnary).comp hRov).ite'
    (computableInPolyTime_pickMinLeft.comp (hqI.prod hR))
    (computableInPolyTime_pickMaxRight.comp (hqI.prod hRov))
  exact (((listIsEmpty' encUnary).comp hR).ite' (snd encPar encSt)
    ((listAppend' hqc (cons' hnx (const []))).prod hnx)).of_enc_eq fun _ ↦ by
    simp only [encSt, Function.comp_apply, curry2_eq]; rfl

private lemma peelChainStep_iterate_inv (ivs : List (ℕ × ℕ)) (rem : List ℕ) (m M : ℕ)
    (hrem : ∀ u ∈ rem, u ≤ M) :
    let st := (PaperLib.SimpleGraph.peelChainStep ivs rem)^[m]
      ([PaperLib.SimpleGraph.pickMinLeft ivs rem], PaperLib.SimpleGraph.pickMinLeft ivs rem)
    st.1.length ≤ m + 1 ∧ (∀ u ∈ st.1, u ≤ M) ∧ st.2 ≤ M := by
  have hfold_in {P : ℕ → ℕ → Prop} [∀ a b, Decidable (P a b)] (a : ℕ) (as : List ℕ) :
      ∀ (ls : List ℕ) (b : ℕ), b ∈ a :: as → (∀ j ∈ ls, j ∈ a :: as) →
        ls.foldl (fun b j ↦ if P b j then j else b) b ∈ a :: as := by
    intro ls; induction ls with
    | nil => intro _ hb _; exact hb
    | cons j ls ih =>
      intro b hb hls; simp only [List.foldl_cons]
      exact ih _ (by split_ifs <;> [exact hls j List.mem_cons_self; exact hb])
        fun u hu ↦ hls u (List.mem_cons_of_mem _ hu)
  have hpm_le (f : List (ℕ × ℕ) → List ℕ → ℕ)
      (hf : ∀ l : List ℕ, f ivs l = 0 ∨ f ivs l ∈ l) (l : List ℕ) (hl : ∀ u ∈ l, u ∈ rem) :
      f ivs l ≤ M := (hf l).elim (fun h ↦ by omega) fun h ↦ hrem _ (hl _ h)
  have hmin_mem (l : List ℕ) : PaperLib.SimpleGraph.pickMinLeft ivs l = 0 ∨
      PaperLib.SimpleGraph.pickMinLeft ivs l ∈ l := by
    cases l with
    | nil => exact Or.inl rfl
    | cons a as => exact Or.inr (hfold_in a as as a List.mem_cons_self
        fun u hu ↦ List.mem_cons_of_mem _ hu)
  have hmax_mem (l : List ℕ) : PaperLib.SimpleGraph.pickMaxRight ivs l = 0 ∨
      PaperLib.SimpleGraph.pickMaxRight ivs l ∈ l := by
    cases l with
    | nil => exact Or.inl rfl
    | cons a as => exact Or.inr (hfold_in a as as a List.mem_cons_self
        fun u hu ↦ List.mem_cons_of_mem _ hu)
  have hgen : ∀ (n c : ℕ) (s : List ℕ × ℕ), s.1.length ≤ c → (∀ u ∈ s.1, u ≤ M) → s.2 ≤ M →
      let s' := (PaperLib.SimpleGraph.peelChainStep ivs rem)^[n] s
      s'.1.length ≤ c + n ∧ (∀ u ∈ s'.1, u ≤ M) ∧ s'.2 ≤ M := by
    intro n; induction n with
    | zero => intro c s h1 h2 h3; exact ⟨by simpa using h1, h2, h3⟩
    | succ n ih =>
      intro c s h1 h2 h3; rw [Function.iterate_succ_apply]
      let R := rem.filter fun u ↦ decide ((ivs.getD s.2 (0, 0)).2 < (ivs.getD u (0, 0)).2)
      let Rov := R.filter fun u ↦ decide ((ivs.getD u (0, 0)).1 ≤ (ivs.getD s.2 (0, 0)).2)
      have hs : let s1 := PaperLib.SimpleGraph.peelChainStep ivs rem s
          s1.1.length ≤ c + 1 ∧ (∀ u ∈ s1.1, u ≤ M) ∧ s1.2 ≤ M := by
        change let s1 := if R.isEmpty then s else
          (let nx := if Rov.isEmpty then PaperLib.SimpleGraph.pickMinLeft ivs R
            else PaperLib.SimpleGraph.pickMaxRight ivs Rov; (s.1 ++ [nx], nx))
          s1.1.length ≤ c + 1 ∧ (∀ u ∈ s1.1, u ≤ M) ∧ s1.2 ≤ M
        dsimp only
        by_cases hR : R.isEmpty = true
        · simp only [hR, ↓reduceIte]; exact ⟨by omega, h2, h3⟩
        · have hnx : (if Rov.isEmpty then PaperLib.SimpleGraph.pickMinLeft ivs R
              else PaperLib.SimpleGraph.pickMaxRight ivs Rov) ≤ M := by
            split_ifs
            · exact hpm_le _ hmin_mem R fun u hu ↦ (List.mem_filter.mp hu).1
            · exact hpm_le _ hmax_mem Rov fun u hu ↦
                (List.mem_filter.mp (List.mem_filter.mp hu).1).1
          have hRf : R.isEmpty = false := Bool.eq_false_iff.mpr hR
          simp only [hRf, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
          exact ⟨by omega, fun u hu ↦ (List.mem_append.mp hu).elim (h2 u)
            fun h ↦ (List.mem_singleton.mp h) ▸ hnx, hnx⟩
      obtain ⟨g1, g2, g3⟩ := ih (c + 1) _ hs.1 hs.2.1 hs.2.2
      exact ⟨by omega, g2, g3⟩
  have hf0 := hpm_le _ hmin_mem rem fun _ h ↦ h
  obtain ⟨g1, g2, g3⟩ := hgen m 1
    ([PaperLib.SimpleGraph.pickMinLeft ivs rem], PaperLib.SimpleGraph.pickMinLeft ivs rem)
    le_rfl (fun u hu ↦ (List.mem_singleton.mp hu) ▸ hf0) hf0
  exact ⟨by omega, g2, g3⟩

private lemma encPair_unary_bound {N L M : ℕ} {st : List ℕ × ℕ} (hLN : L ≤ N) (hMN : M ≤ N)
    (hl : st.1.length ≤ L + 1) (hc : ∀ u ∈ st.1, u ≤ M) (hd : st.2 ≤ M) :
    (encPair (encList encUnary) encUnary st).length ≤ 6 * ((N + 4) * (N + 4)) + 4 := by
  have hc_enc := (length_encList_le_mul encUnary st.1 M fun u hu ↦ by
    simpa using hc u hu).trans ((Nat.mul_le_mul_right _ hl).trans
      (Nat.mul_le_mul (show L + 1 ≤ N + 4 by omega) (show 2 * M + 2 ≤ 2 * (N + 4) by omega)))
  have hM_le : M ≤ (N + 4) * (N + 4) :=
    (show M ≤ 1 * (N + 4) by omega).trans (Nat.mul_le_mul_right _ (show 1 ≤ N + 4 by omega))
  have hmul : (N + 4) * (2 * (N + 4)) = 2 * ((N + 4) * (N + 4)) := by ring
  rw [hmul] at hc_enc
  simp only [length_encPair, encUnary_apply, List.length_replicate]; omega

private lemma list_length_le_encList_unary (l : List ℕ) :
    l.length ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [encList_cons, List.length_append, length_frame,
    List.length_cons]; omega

private lemma foldl_const_eq_iterate {α β : Type} (f : α → α) :
    ∀ (l : List β) (a : α), l.foldl (fun s _ ↦ f s) a = f^[l.length] a
  | [], _ => rfl
  | _ :: ls, a => by
    simp only [List.foldl_cons, List.length_cons, foldl_const_eq_iterate f ls (f a),
      Function.iterate_succ_apply]

private theorem peelChainInit_polyTime :
    ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦
        ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2], PaperLib.SimpleGraph.pickMinLeft x.1 x.2))
      (encPair encUIntervals (encList encUnary)) (encPair (encList encUnary) encUnary) := by
  have hf := computableInPolyTime_pickMinLeft
  have hl : ComputableInPolyTime (fun n : ℕ ↦ [n]) encUnary (encList encUnary) :=
    cons' id' (const [])
  exact ((hl.comp hf).prod hf).of_enc_eq fun _ ↦
    congrArg (encPair (encList encUnary) encUnary) rfl

private def peelFoldStep (p : List (ℕ × ℕ) × List ℕ) (s : List ℕ × ℕ) (_ : ℕ) : List ℕ × ℕ :=
  PaperLib.SimpleGraph.peelChainStep p.1 p.2 s

private theorem peelFoldStep_polyTime :
    ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ)) × ℕ ↦ peelFoldStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUIntervals (encList encUnary))
        (encPair (encList encUnary) encUnary)) encUnary)
      (encPair (encList encUnary) encUnary) :=
  (computableInPolyTime_peelChainStep.comp
    (fst (encPair (encPair encUIntervals (encList encUnary))
      (encPair (encList encUnary) encUnary)) encUnary)).of_enc_eq
    fun _ ↦ congrArg (encPair (encList encUnary) encUnary) rfl

private lemma peelChainFold_polyBounded :
    PolyBounded (fun x ↦ (encPair encUIntervals (encList encUnary) x).length)
      (fun x ↦ 6 * (((encPair encUIntervals (encList encUnary) x).length + 4) *
        ((encPair encUIntervals (encList encUnary) x).length + 4)) + 4) :=
  ((PolyBounded.const 6).mul ((PolyBounded.self.add (.const 4)).mul
    (PolyBounded.self.add (.const 4)))).add (.const 4)

private lemma peelChainFold_state_bound (x : List (ℕ × ℕ) × List ℕ) (k : ℕ) :
    (encPair (encList encUnary) encUnary ((x.2.take k).foldl (peelFoldStep x)
      ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2],
       PaperLib.SimpleGraph.pickMinLeft x.1 x.2))).length ≤
    6 * (((encPair encUIntervals (encList encUnary) x).length + 4) *
      ((encPair encUIntervals (encList encUnary) x).length + 4)) + 4 := by
  have heq : (x.2.take k).foldl (peelFoldStep x)
      ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2], PaperLib.SimpleGraph.pickMinLeft x.1 x.2) =
      (PaperLib.SimpleGraph.peelChainStep x.1 x.2)^[(x.2.take k).length]
        ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2], PaperLib.SimpleGraph.pickMinLeft x.1 x.2) :=
    foldl_const_eq_iterate (PaperLib.SimpleGraph.peelChainStep x.1 x.2) (x.2.take k) _
  rw [heq]
  have hMN : (encList encUnary x.2).length ≤
      (encPair encUIntervals (encList encUnary) x).length := by
    simp only [length_encPair]; omega
  have hLN : (x.2.take k).length ≤ (encPair encUIntervals (encList encUnary) x).length :=
    (show (x.2.take k).length ≤ x.2.length by simp).trans
      ((list_length_le_encList_unary x.2).trans hMN)
  obtain ⟨hl, hc, hd⟩ := peelChainStep_iterate_inv x.1 x.2 (x.2.take k).length
    (encList encUnary x.2).length fun _ h ↦ mem_encList_unary_le h
  exact encPair_unary_bound hLN hMN hl hc hd

private theorem computableInPolyTime_peelChainIter :
    ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦
        (PaperLib.SimpleGraph.peelChainStep x.1 x.2)^[x.2.length]
          ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2], PaperLib.SimpleGraph.pickMinLeft x.1 x.2))
      (encPair encUIntervals (encList encUnary)) (encPair (encList encUnary) encUnary) := by
  have hfold_eq (x : List (ℕ × ℕ) × List ℕ) (l : List ℕ → List ℕ) :
      (l ((fun p : List (ℕ × ℕ) × List ℕ ↦ p.2) x)).foldl
        (peelFoldStep ((fun y : List (ℕ × ℕ) × List ℕ ↦ y) x))
        ((fun y : List (ℕ × ℕ) × List ℕ ↦
          ([PaperLib.SimpleGraph.pickMinLeft y.1 y.2],
           PaperLib.SimpleGraph.pickMinLeft y.1 y.2)) x) =
      (l x.2).foldl (peelFoldStep x)
        ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2],
         PaperLib.SimpleGraph.pickMinLeft x.1 x.2) := by
    have hl : ((fun p : List (ℕ × ℕ) × List ℕ ↦ p.2) x) = x.2 := rfl
    have hp : peelFoldStep ((fun y : List (ℕ × ℕ) × List ℕ ↦ y) x) = peelFoldStep x :=
      congrArg peelFoldStep rfl
    have hi : ((fun y : List (ℕ × ℕ) × List ℕ ↦
        ([PaperLib.SimpleGraph.pickMinLeft y.1 y.2],
         PaperLib.SimpleGraph.pickMinLeft y.1 y.2)) x) =
        ([PaperLib.SimpleGraph.pickMinLeft x.1 x.2],
         PaperLib.SimpleGraph.pickMinLeft x.1 x.2) := rfl
    rw [hl, hp, hi]
  refine (foldlWith (step := peelFoldStep)
    (id' : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List ℕ ↦ x)
      (encPair encUIntervals (encList encUnary)) (encPair encUIntervals (encList encUnary)))
    (snd encUIntervals (encList encUnary)) peelChainInit_polyTime peelFoldStep_polyTime
    peelChainFold_polyBounded fun x k _ ↦ ?_).of_enc_eq
    fun x ↦ congrArg (encPair (encList encUnary) encUnary)
      ((foldl_const_eq_iterate (PaperLib.SimpleGraph.peelChainStep x.1 x.2) x.2 _).symm.trans
        (hfold_eq x fun r ↦ r).symm)
  rw [hfold_eq x (List.take k)]; exact peelChainFold_state_bound x k

private theorem computableInPolyTime_peelIntervalChainList :
    ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List ℕ ↦ PaperLib.SimpleGraph.peelIntervalChainList x.1 x.2)
      (encPair encUIntervals (encList encUnary)) (encList encUnary) :=
  (((listIsEmpty' encUnary).comp (snd encUIntervals (encList encUnary))).ite'
    (const (encIn := encPair encUIntervals (encList encUnary)) (encOut := encList encUnary) [])
    ((fst (encList encUnary) encUnary).comp computableInPolyTime_peelChainIter)).of_enc_eq
    fun _ ↦ congrArg (encList encUnary) (by simp only [Function.comp_apply]; rfl)

/-- For every fixed `bound : ℕ`, `PaperLib.SimpleGraph.peelIntervalRankingList bound` is
polynomial-time computable on multi-tape Turing machines. -/
theorem computableInPolyTime_peelIntervalRankingList (bound : ℕ) :
    ComputableInPolyTime (PaperLib.SimpleGraph.peelIntervalRankingList bound)
      encUIntervals (encList encUnary) := by
  let encSt := encPair (encList encUnary) (encList encUnary)
  let encQ := encPair (encPair encUIntervals encSt) encUnary
  have hround : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦
        PaperLib.SimpleGraph.peelRankingRound q.1.1 bound q.1.2 q.2)
      encQ encSt := by
    have hqI : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ q.1.1)
        encQ encUIntervals := by fun_prop
    have hqst : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ q.1.2)
        encQ encSt := by fun_prop
    have hqrem := (fst (encList encUnary) (encList encUnary)).comp hqst
    have hqrk := (snd (encList encUnary) (encList encUnary)).comp hqst
    have hqrd : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ ↦ q.2)
        encQ encUnary := by fun_prop
    have hc := computableInPolyTime_peelIntervalChainList.comp (hqI.prod hqrem)
    have hrem' := filterWithInput hqrem <| eta2 <|
      bool_not.comp (contains (hc.comp (fst encQ encUnary)) (snd encQ encUnary))
    have hbase := unary_mul' (const 2) (unary_sub' (const (bound - 1)) hqrd)
    have hrk' := mapWithInput (range.comp ((length_list encUnary).comp hqrk)) <| eta2 <| by
      have hpC := hc.comp (fst encQ encUnary)
      have hpB := hbase.comp (fst encQ encUnary)
      have hpR := hqrk.comp (fst encQ encUnary)
      have hi := snd encQ encUnary
      have hmem := contains hpC hi
      have hidx := idxOfWithInput hpC hi
      exact hmem.ite' (unary_add' hpB (unary_mod' hidx (const 2))) (listGetDWithInput hpR hi 0)
    exact (((listIsEmpty' encUnary).comp hqrem).ite' hqst (hrem'.prod hrk')).of_enc_eq fun _ ↦ by
      simp only [Function.comp_apply, curry2_eq]; rfl
  have hlen := length_list (encPair encUnary encUnary)
  have hinit : ComputableInPolyTime
      (fun ivs : List (ℕ × ℕ) ↦ (List.range ivs.length, List.replicate ivs.length 0))
      encUIntervals encSt :=
    ((range.comp hlen).prod (replicate hlen (const (encOut := encUnary) 0))).of_enc_eq fun _ ↦ by
      simp only [Function.comp_apply]; rfl
  let B (ivs : List (ℕ × ℕ)) : ℕ :=
    4 * ((ivs.length + 1) * (2 * (ivs.length + 2 * bound + 2) + 4)) + 4
  have hB : PolyBounded (fun ivs ↦ (encUIntervals ivs).length) B := by
    have h1 := hlen.polyBounded
    dsimp [B]
    exact ((PolyBounded.const 4).mul ((h1.add (.const 1)).mul
      (((PolyBounded.const 2).mul (h1.add (.const (2 * bound + 2)))).add (.const 4)))).add
      (.const 4)
  have hfold : ComputableInPolyTime
      (fun ivs : List (ℕ × ℕ) ↦ (List.range bound).foldl
        (PaperLib.SimpleGraph.peelRankingRound ivs bound)
        (List.range ivs.length, List.replicate ivs.length 0))
      encUIntervals encSt := by
    refine foldlWith (step := fun ivs ↦ PaperLib.SimpleGraph.peelRankingRound ivs bound)
      (id' : ComputableInPolyTime (fun ivs : List (ℕ × ℕ) ↦ ivs) encUIntervals encUIntervals)
      (const (encIn := encUIntervals) (encOut := encList encUnary) (List.range bound))
      hinit hround hB fun ivs k _ ↦ ?_
    have hinv : ∀ (l : List ℕ),
        let st := l.foldl (PaperLib.SimpleGraph.peelRankingRound ivs bound)
          (List.range ivs.length, List.replicate ivs.length 0)
        st.1.length ≤ ivs.length ∧ (∀ u ∈ st.1, u ≤ ivs.length) ∧
        st.2.length = ivs.length ∧ (∀ r ∈ st.2, r ≤ 2 * bound + 1) := by
      intro l; induction l using List.reverseRecOn with
      | nil =>
        exact ⟨by simp, fun u hu ↦ (List.mem_range.mp hu).le, by simp,
          fun r hr ↦ by simp [List.eq_of_mem_replicate hr]⟩
      | append_singleton ls rd ih =>
        dsimp only; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨h1, h2, h3, h4⟩ := ih
        set prev := List.foldl (PaperLib.SimpleGraph.peelRankingRound ivs bound)
          (List.range ivs.length, List.replicate ivs.length 0) ls
        let c := PaperLib.SimpleGraph.peelIntervalChainList ivs prev.1
        let next : List ℕ × List ℕ :=
          if prev.1.isEmpty then prev else
            (prev.1.filter (fun i ↦ !c.contains i),
             (List.range prev.2.length).map fun i ↦
               if c.contains i then 2 * (bound - 1 - rd) +
                 c.idxOf i % 2 else prev.2.getD i 0)
        change next.1.length ≤ ivs.length ∧ (∀ u ∈ next.1, u ≤ ivs.length) ∧
          next.2.length = ivs.length ∧ (∀ r ∈ next.2, r ≤ 2 * bound + 1)
        dsimp only [next]
        split_ifs
        · exact ⟨h1, h2, h3, h4⟩
        · refine ⟨(List.length_filter_le _ _).trans h1,
            fun u hu ↦ h2 u (List.mem_filter.mp hu).1,
            by simp only [List.length_map, List.length_range]; exact h3, fun r hr ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          split_ifs
          · omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.mp hi)]
            exact h4 _ (List.getElem_mem _)
    obtain ⟨h1, h2, h3, h4⟩ := hinv ((List.range bound).take k)
    let M := ivs.length + 2 * bound + 2
    have hb1 : ivs.length * (2 * M + 2) ≤ (ivs.length + 1) * (2 * M + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    have he1 := ((length_encList_le_mul encUnary _ M fun u hu ↦ by
      have := h2 u hu; simp; omega).trans (Nat.mul_le_mul_right _ h1)).trans hb1
    have he2 := ((length_encList_le_mul encUnary _ M fun r hr ↦ by
      have := h4 r hr; simp; omega).trans (by rw [h3])).trans hb1
    simp only [encSt, length_encPair]; dsimp only [B, M] at he1 he2 ⊢; omega
  exact ((snd (encList encUnary) (encList encUnary)).comp hfold).of_enc_eq fun _ ↦ by
    simp only [Function.comp_apply]; rfl

/-- `canonicalEdges G verts` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime (fun x : Graph × List ℕ ↦ canonicalEdges x.1 x.2)
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by
  let encIn := encPair encGraph (encList encNat)
  let encP2 : CanonEdgeIn ↪ List Bool := encPair (encPair encIn encNat) encNat
  have hG2 : ComputableInPolyTime (fun q : CanonEdgeIn ↦ q.1.1.1) encP2 encGraph := by fun_prop
  have hu2 : ComputableInPolyTime (fun q : CanonEdgeIn ↦ q.1.2) encP2 encNat := by fun_prop
  have hw2 : ComputableInPolyTime (fun q : CanonEdgeIn ↦ q.2) encP2 encNat := by fun_prop
  have hp2 : ComputableInPolyTime (fun q : CanonEdgeIn ↦ (q.1.2, q.2)) encP2
      (encPair encNat encNat) := by fun_prop
  exact (flatMapWithInput (snd encGraph (encList encNat)) <| eta2 <| mapWithInput
    (filterWithInput ((snd encGraph (encList encNat)).comp (fst encIn encNat))
      (eta2 (Graph.computableInPolyTime_adjBool_comp hG2 hu2 hw2))) (eta2 hp2)).of_enc_eq
    fun _ ↦ by simp only [Function.comp_apply, curry2_eq]; rfl

/-- For every fixed `bound : ℕ`, `initRankedState bound` is computable in deterministic polynomial
time on multi-tape Turing machines. -/
theorem computableInPolyTime_initRankedState (bound : ℕ) :
    ComputableInPolyTime (fun x : Graph × List (List ℕ) ↦ initRankedState bound x.1 x.2)
      (encPair encGraph encBags) encRankedState := by
  let encIn := encPair encGraph encBags; let encP := encPair encIn encNat
  have hG := fst encGraph encBags; have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hcb := computableInPolyTime_dedupBags.comp (hV.prod (snd encGraph encBags))
  have hℓ := (length_list (encList encNat)).comp hcb
  have hivs_step := by
    have hpCB := hcb.comp (fst encIn encNat); have hpR := range.comp (hℓ.comp (fst encIn encNat))
    have hpred := eta2 (elem_polyTime
      (listGetDWithInput (hpCB.comp (fst encP encUnary)) (snd encP encUnary) [])
      ((snd encIn encNat).comp (fst encP encUnary)))
    exact (optionGetDWithInput (findWithInput hpR hpred) (const 0)).prod
      (optionGetDWithInput (findWithInput ((listReverse encUnary).comp hpR) hpred) (const 0))
  have hrl := (computableInPolyTime_peelIntervalRankingList bound).comp
    (mapWithInput hV (eta2 hivs_step))
  have hrp := mapWithInput (range.comp ((length_list encNat).comp hV)) <| eta2 <|
    (listGetDWithInput (hV.comp (fst encIn encUnary)) (snd encIn encUnary) 0).prod
    (listGetDWithInput (hrl.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
  exact (encRankedState_mk_polyTime hV (computableInPolyTime_canonicalEdges.comp (hG.prod hV))
    hcb hrp).of_enc_eq fun _ ↦ by simp only [Function.comp_apply, curry2_eq]; rfl

/-- `satMul cap a b` is polynomial-time computable in unary. -/
theorem computableInPolyTime_satMul :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ satMul x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  change ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ min x.1.1 (x.1.2 * x.2)) _ _; fun_prop

/-- `satPow2 cap e` is polynomial-time computable in unary. -/
theorem computableInPolyTime_satPow2 :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ satPow2 x.1 x.2)
      (encPair encUnary encUnary) encUnary := by
  change ComputableInPolyTime
    (fun x : ℕ × ℕ ↦ (fun y ↦ min x.1 (y + y))^[min x.1 x.2] (min x.1 1)) _ _
  have hcap := fst encUnary encUnary
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ ↦ min q.1 (q.2 + q.2))
      (encPair encUnary encUnary) encUnary := by fun_prop
  refine iterateWith (step := fun cap v ↦ min cap (v + v)) hcap
    (unary_min.comp id') (unary_min.comp (hcap.prod (const 1))) hstep
    hcap.polyBounded fun x k _ ↦ ?_
  simp only [encUnary_apply, List.length_replicate]
  cases k with
  | zero => exact min_le_left _ _
  | succ k => rw [Function.iterate_succ_apply']; exact min_le_left _ _

/-- `satDelta r cap q i` is polynomial-time computable in unary for every fixed `r : ℕ`. -/
theorem computableInPolyTime_satDelta (r : ℕ) :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ satDelta r x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let dstep (cap q d : ℕ) : ℕ :=
    satPow2 cap (satPow2 cap (satMul cap d (satPow2 cap (satMul cap (20 * r ^ 2) q))))
  have heq (cap q : ℕ) : ∀ i : ℕ, satDelta r cap q i = (dstep cap q)^[i - 1] (min cap (3 * r)) := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      cases i with
      | zero => rfl
      | succ i =>
        change dstep cap q (satDelta r cap q (i + 1)) = (dstep cap q)^[i + 1] (min cap (3 * r))
        simp only [Nat.add_sub_cancel] at ih
        rw [Function.iterate_succ_apply', ih]
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have hpar := fst (encPair encUnary encUnary) encUnary
  have hcap := (fst encUnary encUnary).comp hpar
  have hi := snd (encPair encUnary encUnary) encUnary
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ dstep p.1.1 p.1.2 p.2)
      encQ encUnary := by
    dsimp [dstep]
    have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) encQ encUnary := by fun_prop
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) encQ encUnary := by fun_prop
    have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2) encQ encUnary := by fun_prop
    have h1 := computableInPolyTime_satMul.comp ((hc.prod (const (20 * r ^ 2))).prod hq)
    have h2 := computableInPolyTime_satPow2.comp (hc.prod h1)
    have h3 := computableInPolyTime_satMul.comp ((hc.prod hd).prod h2)
    have h4 := computableInPolyTime_satPow2.comp (hc.prod h3)
    exact computableInPolyTime_satPow2.comp (hc.prod h4)
  refine (iterateWith (step := fun par d ↦ dstep par.1 par.2 d) hpar (unary_sub' hi (const 1))
    (unary_min.comp (hcap.prod (const (3 * r))))
    hstep hcap.polyBounded fun x k _ ↦ ?_).of_enc_eq fun x ↦ congrArg encUnary (heq x.1.1 x.1.2 x.2)
  simp only [encUnary_apply, List.length_replicate]
  cases k with
  | zero => exact min_le_left _ _
  | succ k =>
    rw [Function.iterate_succ_apply']
    dsimp [dstep]; rw [satPow2_eq]; exact min_le_left _ _

private theorem computableInPolyTime_toGraph :
    ComputableInPolyTime RankedState.toGraph encRankedState encGraph := by
  change ComputableInPolyTime (fun st : RankedState ↦ Graph.mk st.verts st.edges) _ _; fun_prop

private theorem computableInPolyTime_rankOf :
    ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.rankOf x.2)
      (encPair encRankedState encNat) encUnary := by
  let encIn := encPair encRankedState encNat
  have hrk : ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.ranks) encIn
      (encList (encPair encNat encUnary)) := by fun_prop
  have hf := findWithInput hrk <| eta2 <| beq
    ((fst encNat encUnary).comp (snd encIn (encPair encNat encUnary)))
    ((snd encRankedState encNat).comp (fst encIn (encPair encNat encUnary)))
  exact ((optionIsSome hf).ite'
    ((snd encNat encUnary).comp (optionGetDWithInput hf (const (encOut :=
      encPair encNat encUnary) (0, 0))))
    (const 0)).of_enc_eq fun x ↦ by
      have hopt (o : Option (ℕ × ℕ)) :
          (o.map Prod.snd).getD 0 = if o.isSome then (o.getD (0, 0)).2 else 0 := by
        cases o <;> rfl
      change encUnary (((x.1.ranks.find? fun vr ↦ vr.1 == x.2).map Prod.snd).getD 0) = _
      simp only [hopt, Function.comp_apply, curry2_eq]; rfl

private theorem computableInPolyTime_bagCountOf :
    ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.bagCountOf x.2)
      (encPair encRankedState encNat) encUnary := by
  let encIn := encPair encRankedState encNat
  have hbags : ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.bags) encIn encBags := by
    fun_prop
  exact ((length_list (encList encNat)).comp
    (filterWithInput hbags (eta2
      (elem_polyTime (snd encIn (encList encNat))
        ((snd encRankedState encNat).comp (fst encIn (encList encNat))))))).of_enc_eq fun _ ↦ by
    simp only [Function.comp_apply, curry2_eq]; rfl

private theorem computableInPolyTime_execBlockMap :
    ComputableInPolyTime
      (fun x : BlockMapIn ↦ execBlockMap x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair encRankedState encUnary) encUnary) encUnary) encNat)
      encNat := by
  let encT : BlockMapIn ↪ List Bool :=
    encPair (encPair (encPair (encPair encRankedState encUnary) encUnary) encUnary) encNat
  have hst : ComputableInPolyTime (fun x : BlockMapIn ↦ x.1.1.1.1) encT encRankedState := by
    fun_prop
  have hbags : ComputableInPolyTime (fun x : BlockMapIn ↦ x.1.1.1.1.bags) encT encBags := by
    fun_prop
  have ha1 : ComputableInPolyTime (fun x : BlockMapIn ↦ x.1.1.1.2) encT encUnary := by fun_prop
  have hb1 : ComputableInPolyTime (fun x : BlockMapIn ↦ x.1.1.2) encT encUnary := by fun_prop
  have ha2 : ComputableInPolyTime (fun x : BlockMapIn ↦ x.1.2) encT encUnary := by fun_prop
  have hu : ComputableInPolyTime (fun x : BlockMapIn ↦ x.2) encT encNat := by fun_prop
  have hrg := range.comp (unary_add' (unary_sub' hb1 ha1) (const 1))
  have hfd := findWithInput hrg <| eta2 <| by
    have hB := listGetDWithInput (hbags.comp (fst encT encUnary))
      (unary_add' (ha1.comp (fst encT encUnary)) (snd encT encUnary)) []
    have hqu := hu.comp (fst encT encUnary)
    exact elem_polyTime hB hqu
  have hd := optionGetDWithInput hfd (const 0)
  have hB2 := listGetDWithInput hbags (unary_add' ha2 hd) []
  have hru := computableInPolyTime_rankOf.comp (hst.prod hu)
  have hfw := findWithInput hB2 <| eta2 <| unary_beq
    (computableInPolyTime_rankOf.comp ((hst.comp (fst encT encNat)).prod (snd encT encNat)))
    (hru.comp (fst encT encNat))
  exact ((optionIsSome hfd).ite' (optionGetDWithInput hfw hu) hu).of_enc_eq fun x ↦ by
    change encNat (match (List.range (x.1.1.2 - x.1.1.1.2 + 1)).find?
        fun d ↦ (x.1.1.1.1.bags.getD (x.1.1.1.2 + d) []).elem x.2 with
      | none => x.2
      | some d => ((x.1.1.1.1.bags.getD (x.1.2 + d) []).find?
          fun w ↦ x.1.1.1.1.rankOf w == x.1.1.1.1.rankOf x.2).getD x.2) = _
    simp only [Function.comp_apply, curry2_eq]
    rcases opt_cases (List.find? (fun d ↦ List.elem x.2
      (x.1.1.1.1.bags.getD (x.1.1.1.2 + d) [])) (List.range (x.1.1.2 - x.1.1.1.2 + 1))) with
      h | ⟨d, h⟩ <;>
      simp only [h, Option.isSome, Option.getD, Bool.false_eq_true, eq_self, ↓reduceIte]

private theorem computableInPolyTime_isBlockIsoBool (r : ℕ) :
    ComputableInPolyTime
      (fun x : BlockIsoIn ↦
        isBlockIsoBool r x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair (encPair encRankedState (encList encNat))
        encUnary) encUnary) encUnary) encUnary) encBool := by
  let encT : BlockIsoIn ↪ List Bool :=
    encPair (encPair (encPair (encPair (encPair encRankedState (encList encNat))
      encUnary) encUnary) encUnary) encUnary
  let encTU := encPair encT encUnary; let encTUU := encPair encTU encUnary
  let encTN := encPair encT encNat; let encTNN := encPair encTN encNat
  have hst : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.1.1.1.1) encT encRankedState := by
    fun_prop
  have hV : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.1.1.1.1.verts) encT
      (encList encNat) := by fun_prop
  have hbags : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.1.1.1.1.bags) encT encBags := by
    fun_prop
  have hTl : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.1.1.1.2) encT (encList encNat) := by
    fun_prop
  have ha1 : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.1.1.2) encT encUnary := by fun_prop
  have hb1 : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.1.2) encT encUnary := by fun_prop
  have ha2 : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.1.2) encT encUnary := by fun_prop
  have hb2 : ComputableInPolyTime (fun x : BlockIsoIn ↦ x.2) encT encUnary := by fun_prop
  have hℓ := (length_list (encList encNat)).comp hbags; have hsp := unary_sub' hb1 ha1
  have hsp1 := range.comp (unary_add' hsp (const 1))
  have hg0 := bool_and' (bool_and' (bool_and' (bool_and'
    (unary_le' ha1 hb1) (unary_le' ha2 hb2)) (unary_lt' hb1 hℓ)) (unary_lt' hb2 hℓ))
    (unary_beq hsp (unary_sub' hb2 ha2))
  have hp1 := allWithInput hsp1 <| eta2 <|
      allWithInput (const (encIn := encTU) (encOut :=
        encList encUnary) (List.range r)) <| eta2 <| by
    have hqst : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.1.1.1.1) encTUU
        encRankedState := by fun_prop
    have hqbg : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.1.1.1.1.bags) encTUU
        encBags := by fun_prop
    have hqa1 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.1.1.2) encTUU
        encUnary := by fun_prop
    have hqa2 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.2) encTUU
        encUnary := by fun_prop
    have hqd : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.2) encTUU encUnary := by
      fun_prop
    have hqi : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.2) encTUU encUnary := by
      fun_prop
    have hB1 := listGetDWithInput hqbg (unary_add' hqa1 hqd) []
    have hB2 := listGetDWithInput hqbg (unary_add' hqa2 hqd) []
    exact beq (anyWithInput hB1 (eta2 (unary_beq (computableInPolyTime_rankOf.comp
      ((hqst.comp (fst encTUU encNat)).prod (snd encTUU encNat))) (hqi.comp (fst encTUU encNat)))))
      (anyWithInput hB2 (eta2 (unary_beq (computableInPolyTime_rankOf.comp
        ((hqst.comp (fst encTUU encNat)).prod (snd encTUU encNat)))
        (hqi.comp (fst encTUU encNat)))))
  have hp2 := allWithInput (range.comp hsp) <| eta2 <|
      allWithInput (const (encIn := encTU) (encOut :=
        encList encUnary) (List.range r)) <| eta2 <| by
    have hqst : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.1.1.1.1) encTUU
        encRankedState := by fun_prop
    have hqbg : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.1.1.1.1.bags) encTUU
        encBags := by fun_prop
    have hqa1 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.1.1.2) encTUU
        encUnary := by fun_prop
    have hqa2 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.1.1.2) encTUU
        encUnary := by fun_prop
    have hqd := unary_add' (by fun_prop :
      ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.2) encTUU encUnary) (const 1)
    have hqi : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.2) encTUU encUnary := by
      fun_prop
    have hq1 := unary_add' hqa1 hqd; have hq2 := unary_add' hqa2 hqd
    have hB1 := listGetDWithInput hqbg hq1 []
    have hP1 := listGetDWithInput hqbg (unary_sub' hq1 (const 1)) []
    have hB2 := listGetDWithInput hqbg hq2 []
    have hP2 := listGetDWithInput hqbg (unary_sub' hq2 (const 1)) []
    have hrk_eq := unary_beq (computableInPolyTime_rankOf.comp
      ((hqst.comp (fst encTUU encNat)).prod (snd encTUU encNat))) (hqi.comp (fst encTUU encNat))
    exact beq (anyWithInput hB1 (eta2 (bool_and' hrk_eq
        (bool_not.comp (elem_polyTime (hP1.comp (fst encTUU encNat)) (snd encTUU encNat))))))
      (anyWithInput hB2 (eta2 (bool_and' hrk_eq
        (bool_not.comp (elem_polyTime (hP2.comp (fst encTUU encNat)) (snd encTUU encNat))))))
  have hsub {fa : BlockIsoIn → ℕ} (ha : ComputableInPolyTime fa encT encUnary) :=
    filterWithInput hV <| eta2 <| bool_or.comp <|
      (elem_polyTime (hTl.comp (fst encT encNat)) (snd encT encNat)).prod <|
      anyWithInput (hsp1.comp (fst encT encNat)) <| eta2 <| elem_polyTime
        (listGetDWithInput (hbags.comp ((fst encT encNat).comp (fst encTN encUnary)))
          (unary_add' (ha.comp ((fst encT encNat).comp (fst encTN encUnary)))
            (snd encTN encUnary)) [])
        ((snd encT encNat).comp (fst encTN encUnary))
  have hsub1 := hsub ha1; have hsub2 := hsub ha2
  have hf1 : ComputableInPolyTime
      (fun q : BlockIsoIn × ℕ ↦ execBlockMap q.1.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.2)
      encTN encNat :=
    (computableInPolyTime_execBlockMap.comp
      (((((hst.comp (fst encT encNat)).prod (ha1.comp (fst encT encNat))).prod
        (hb1.comp (fst encT encNat))).prod (ha2.comp (fst encT encNat))).prod
        (snd encT encNat))).of_enc_eq fun _ ↦ by simp only [Function.comp_apply]
  have hc_len := unary_beq ((length_list encNat).comp hsub1) ((length_list encNat).comp hsub2)
  have hc_map := allWithInput hsub1 (eta2 (elem_polyTime (hsub2.comp (fst encT encNat)) hf1))
  have hinj_pred : ComputableInPolyTime
      (fun q : (BlockIsoIn × ℕ) × ℕ ↦
        decide (q.1.2 = q.2) ||
          (execBlockMap q.1.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.2 !=
           execBlockMap q.1.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.2))
      encTNN encBool := by
    have hu1 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.2) encTNN encNat := by
      fun_prop
    have hu2 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.2) encTNN encNat := by
      fun_prop
    have hfu1 := hf1.comp (fst encTN encNat)
    have hfu2 := hf1.comp (((fst encT encNat).comp (fst encTN encNat)).prod hu2)
    exact (bool_or.comp ((beq hu1 hu2).prod (bool_not.comp (beq hfu1 hfu2)))).of_enc_eq fun q ↦ by
      by_cases h : q.1.2 = q.2 <;> simp [h, _root_.bne]
  have hc_inj := allWithInput hsub1 (eta2 (allWithInput (hsub1.comp (fst encT encNat))
    (eta2 hinj_pred)))
  have hc_T := allWithInput hTl (eta2 (beq hf1 (snd encT encNat)))
  have hG := computableInPolyTime_toGraph.comp hst
  have hc_adj := allWithInput hsub1 <| eta2 <| allWithInput (hsub1.comp (fst encT encNat)) <|
      eta2 <| by
    have hqG := hG.comp ((fst encT encNat).comp (fst encTN encNat))
    have hu1 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.1.2) encTNN encNat := by
      fun_prop
    have hu2 : ComputableInPolyTime (fun q : (BlockIsoIn × ℕ) × ℕ ↦ q.2) encTNN encNat := by
      fun_prop
    have hfu1 := hf1.comp (fst encTN encNat)
    have hfu2 := hf1.comp (((fst encT encNat).comp (fst encTN encNat)).prod hu2)
    exact beq (Graph.computableInPolyTime_adjBool_comp hqG hu1 hu2)
      (Graph.computableInPolyTime_adjBool_comp hqG hfu1 hfu2)
  exact (bool_and' (bool_and' (bool_and' hg0 hp1) hp2)
    (bool_and' (bool_and' (bool_and' (bool_and' hc_len hc_map) hc_inj) hc_T) hc_adj)).of_enc_eq
    fun _ ↦ by simp only [Function.comp_apply, curry2_eq]; rfl

private theorem computableInPolyTime_execSplice :
    ComputableInPolyTime
      (fun x : SpliceIn ↦ execSplice x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair encRankedState (encList encNat))
        encUnary) encUnary) encUnary) encRankedState := by
  let encT : SpliceIn ↪ List Bool :=
    encPair (encPair (encPair (encPair encRankedState (encList encNat))
      encUnary) encUnary) encUnary
  let encTN := encPair encT encNat; let encTNN := encPair encTN encNat
  have hst : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.1.1.1) encT encRankedState := by fun_prop
  have hV : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.1.1.1.verts) encT (encList encNat) := by
    fun_prop
  have hbags : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.1.1.1.bags) encT encBags := by fun_prop
  have hranks : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.1.1.1.ranks) encT
      (encList (encPair encNat encUnary)) := by fun_prop
  have hG := computableInPolyTime_toGraph.comp hst
  have hTl : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.1.1.2) encT (encList encNat) := by
    fun_prop
  have hL : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.1.2) encT encUnary := by fun_prop
  have hp0 : ComputableInPolyTime (fun x : SpliceIn ↦ x.1.2) encT encUnary := by fun_prop
  have hq0 : ComputableInPolyTime (fun x : SpliceIn ↦ x.2) encT encUnary := by fun_prop
  have hℓ := (length_list (encList encNat)).comp hbags
  have hBp := listGetDWithInput hbags hp0 []; have hBq := listGetDWithInput hbags hq0 []
  let isMidFn (q : SpliceIn × ℕ) : Bool :=
    !q.1.1.1.1.2.elem q.2 && !(q.1.1.1.1.1.bags.getD q.1.1.2 []).elem q.2 &&
    !(q.1.1.1.1.1.bags.getD q.1.2 []).elem q.2 &&
    (List.range (q.1.2 - q.1.1.2 - 1)).any fun d ↦
      (q.1.1.1.1.1.bags.getD (q.1.1.2 + 1 + d) []).elem q.2
  have hisMid : ComputableInPolyTime isMidFn encTN encBool := by
    have f1 := elem_polyTime (hTl.comp (fst encT encNat)) (snd encT encNat)
    have f2 := elem_polyTime (hBp.comp (fst encT encNat)) (snd encT encNat)
    have f3 := elem_polyTime (hBq.comp (fst encT encNat)) (snd encT encNat)
    have h1 := bool_and' (bool_and' (bool_not.comp f1) (bool_not.comp f2)) (bool_not.comp f3)
    have hrg := range.comp (unary_sub'
      (unary_sub' (hq0.comp (fst encT encNat)) (hp0.comp (fst encT encNat))) (const 1))
    have h2 := anyWithInput hrg <| eta2 <| elem_polyTime
      (listGetDWithInput (hbags.comp ((fst encT encNat).comp (fst encTN encUnary)))
        (unary_add' (unary_add' (hp0.comp ((fst encT encNat).comp (fst encTN encUnary))) (const 1))
          (snd encTN encUnary)) []) ((snd encT encNat).comp (fst encTN encUnary))
    exact (bool_and' h1 h2).of_enc_eq fun _ ↦ rfl
  let isRightFn (q : SpliceIn × ℕ) : Bool :=
    !q.1.1.1.1.2.elem q.2 && !(q.1.1.1.1.1.bags.getD q.1.2 []).elem q.2 &&
    (List.range (q.1.1.1.1.1.bags.length - q.1.2 - 1)).any fun d ↦
      (q.1.1.1.1.1.bags.getD (q.1.2 + 1 + d) []).elem q.2
  have hisRight : ComputableInPolyTime isRightFn encTN encBool := by
    have f1 := elem_polyTime (hTl.comp (fst encT encNat)) (snd encT encNat)
    have f2 := elem_polyTime (hBq.comp (fst encT encNat)) (snd encT encNat)
    have h1 := bool_and' (bool_not.comp f1) (bool_not.comp f2)
    have hrg := range.comp (unary_sub'
      (unary_sub' (hℓ.comp (fst encT encNat)) (hq0.comp (fst encT encNat))) (const 1))
    have h2 := anyWithInput hrg <| eta2 <| elem_polyTime
      (listGetDWithInput (hbags.comp ((fst encT encNat).comp (fst encTN encUnary)))
        (unary_add' (unary_add' (hq0.comp ((fst encT encNat).comp (fst encTN encUnary))) (const 1))
          (snd encTN encUnary)) []) ((snd encT encNat).comp (fst encTN encUnary))
    exact (bool_and' h1 h2).of_enc_eq fun _ ↦ rfl
  have hV' := filterWithInput hV <| eta2 <| bool_not.comp <| bool_or.comp <| hisMid.prod
    (bool_and' (elem_polyTime (hBq.comp (fst encT encNat)) (snd encT encNat))
      (bool_not.comp (elem_polyTime (hTl.comp (fst encT encNat)) (snd encT encNat))))
  let addRFn (q : (SpliceIn × ℕ) × ℕ) : Bool :=
    isRightFn q.1 && (q.1.1.1.1.1.1.bags.getD q.1.1.1.2 []).elem q.2 &&
    (q.1.1.1.1.1.1.bags.getD q.1.1.2 []).any fun z ↦ !q.1.1.1.1.1.2.elem z &&
      (q.1.1.1.1.1.1.rankOf z == q.1.1.1.1.1.1.rankOf q.2) &&
      q.1.1.1.1.1.1.toGraph.adjBool q.1.2 z
  have haddR : ComputableInPolyTime addRFn encTNN encBool := by
    have hqT : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ q.1.1) encTNN encT := by fun_prop
    have hu : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ q.1.2) encTNN encNat := by
      fun_prop
    have hw : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ q.2) encTNN encNat := by fun_prop
    have hc1 := bool_and' (hisRight.comp (fst encTN encNat)) (elem_polyTime (hBp.comp hqT) hw)
    have hpT := hqT.comp (fst encTNN encNat); have hpS := (hst.comp hqT).comp (fst encTNN encNat)
    have hc2 := anyWithInput (hBq.comp hqT) <| eta2 <| bool_and'
      (bool_and' (bool_not.comp (elem_polyTime (hTl.comp hpT) (snd encTNN encNat)))
        (unary_beq (computableInPolyTime_rankOf.comp (hpS.prod (snd encTNN encNat)))
          (computableInPolyTime_rankOf.comp (hpS.prod (hw.comp (fst encTNN encNat))))))
      (Graph.computableInPolyTime_adjBool_comp ((hG.comp hqT).comp (fst encTNN encNat))
        (hu.comp (fst encTNN encNat)) (snd encTNN encNat))
    exact (bool_and' hc1 hc2).of_enc_eq fun _ ↦ rfl
  have hadj' : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ decide (q.1.2 ≠ q.2) &&
      (q.1.1.1.1.1.1.toGraph.adjBool q.1.2 q.2 || addRFn q || addRFn ((q.1.1, q.2), q.1.2)))
      encTNN encBool := by
    have hqT : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ q.1.1) encTNN encT := by fun_prop
    have hu : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ q.1.2) encTNN encNat := by
      fun_prop
    have hw : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ q.2) encTNN encNat := by fun_prop
    have hne : ComputableInPolyTime (fun q : (SpliceIn × ℕ) × ℕ ↦ decide (q.1.2 ≠ q.2))
        encTNN encBool := (bool_not.comp (beq hu hw)).of_enc_eq fun q ↦ by
      by_cases h : q.1.2 = q.2 <;> simp [h]
    exact (bool_and' hne (bool_or.comp ((bool_or.comp
      ((Graph.computableInPolyTime_adjBool_comp (hG.comp hqT) hu hw).prod haddR)).prod
      (haddR.comp ((hqT.prod hw).prod hu))))).of_enc_eq fun _ ↦ rfl
  have hed' := flatMapWithInput hV' <| eta2 <| mapWithInput
    (filterWithInput (hV'.comp (fst encT encNat)) (eta2 hadj'))
    (eta2 (((snd encT encNat).comp (fst encTN encNat)).prod (snd encTN encNat)))
  have hπ : ComputableInPolyTime (fun q : SpliceIn × ℕ ↦
      if (q.1.1.1.1.1.bags.getD q.1.2 []).elem q.2 && !q.1.1.1.1.2.elem q.2 then
        execBlockMap q.1.1.1.1.1 (q.1.2 - q.1.1.1.2) (q.1.2 + q.1.1.1.2) (q.1.1.2 - q.1.1.1.2) q.2
      else q.2) encTN encNat := by
    have hx := fst encT encNat; have hy := snd encT encNat
    have hcond := bool_and' (elem_polyTime (hBq.comp hx) hy)
      (bool_not.comp (elem_polyTime (hTl.comp hx) hy))
    have hex := computableInPolyTime_execBlockMap.comp (((((hst.comp hx).prod
      (unary_sub' (hq0.comp hx) (hL.comp hx))).prod (unary_add' (hq0.comp hx) (hL.comp hx))).prod
      (unary_sub' (hp0.comp hx) (hL.comp hx))).prod hy)
    exact (hcond.ite' hex hy).of_enc_eq fun _ ↦ rfl
  let encTB := encPair encT (encList encNat); let encTBN := encPair encTB encNat
  have hbL := mapWithInput (listTakeWithInput hbags (unary_add' hp0 (const 1))) <| eta2 <|
    filterWithInput (hV'.comp (fst encT (encList encNat))) <| eta2 <|
      elem_polyTime ((snd encT (encList encNat)).comp (fst encTB encNat)) (snd encTB encNat)
  have hbR := mapWithInput (listDropWithInput hbags (unary_add' hq0 (const 1))) <| eta2 <|
    filterWithInput (hV'.comp (fst encT (encList encNat))) <| eta2 <|
      anyWithInput ((snd encT (encList encNat)).comp (fst encTB encNat)) <| eta2 <| beq
        (hπ.comp
          ((((fst encT (encList encNat)).comp (fst encTB encNat)).comp
            (fst encTBN encNat)).prod (snd encTBN encNat)))
        ((snd encTB encNat).comp (fst encTBN encNat))
  have hbags' := listAppend' hbL hbR
  have hranks' := filterWithInput hranks <| eta2 <|
    elem_polyTime (hV'.comp (fst encT (encPair encNat encUnary)))
      ((fst encNat encUnary).comp (snd encT (encPair encNat encUnary)))
  exact (encRankedState_mk_polyTime hV' hed' hbags' hranks').of_enc_eq fun _ ↦ by
    simp only [Function.comp_apply, curry2_eq, isMidFn, addRFn, isRightFn]; rfl

private theorem computableInPolyTime_greedyIsoStarts (r : ℕ) :
    ComputableInPolyTime
      (fun x : GreedyIn ↦
        greedyIsoStarts r x.1.1.1.1.1.1 x.1.1.1.1.1.2 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encRankedState (encList encNat))
        encUnary) encUnary) encUnary) encUnary) encUnary) (encList encUnary) := by
  let encT : GreedyIn ↪ List Bool := encPair (encPair (encPair (encPair (encPair
    (encPair encRankedState (encList encNat)) encUnary) encUnary) encUnary) encUnary) encUnary
  let encQ : GreedyStepIn ↪ List Bool := encPair (encPair encT (encList encUnary)) encUnary
  let stepG (x : GreedyIn) (acc : List ℕ) (s : ℕ) : List ℕ :=
    let st := x.1.1.1.1.1.1; let Tl := x.1.1.1.1.1.2; let a₄ := x.1.1.1.1.2
    let Δ := x.1.1.1.2; let L := x.1.1.2; let p₀ := x.1.2; let q₀ := x.2
    let span := q₀ - p₀ + 2 * L; let gap := 4 * span + 6 * L + 6 * Δ
    if decide (p₀ - L + gap < s) && decide (s + span + 4 * L + 4 * Δ ≤ a₄) &&
       (acc.all fun prev ↦ decide (prev + gap < s)) &&
       isBlockIsoBool r st Tl (p₀ - L) (q₀ + L) s (s + span) then acc ++ [s] else acc
  have hstep : ComputableInPolyTime (fun q : GreedyStepIn ↦ stepG q.1.1 q.1.2 q.2)
      encQ (encList encUnary) := by
    have hacc : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.2) encQ (encList encUnary) := by
      fun_prop
    have hs : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.2) encQ encUnary := by fun_prop
    have hst : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.1.1.1.1.1.1) encQ
        encRankedState := by fun_prop
    have hTl : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.1.1.1.1.1.2) encQ
        (encList encNat) := by fun_prop
    have ha4 : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.1.1.1.1.2) encQ encUnary := by
      fun_prop
    have hΔ : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.1.1.1.2) encQ encUnary := by
      fun_prop
    have hL : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.1.1.2) encQ encUnary := by
      fun_prop
    have hp0 : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.1.2) encQ encUnary := by fun_prop
    have hq0 : ComputableInPolyTime (fun q : GreedyStepIn ↦ q.1.1.2) encQ encUnary := by fun_prop
    have hsp := unary_add' (unary_sub' hq0 hp0) (unary_mul' (const 2) hL)
    have hgp := unary_add' (unary_add' (unary_mul' (const 4) hsp) (unary_mul' (const 6) hL))
      (unary_mul' (const 6) hΔ)
    have hc1 := unary_lt' (unary_add' (unary_sub' hp0 hL) hgp) hs
    have hc2 := unary_le' (unary_add' (unary_add' (unary_add' hs hsp)
      (unary_mul' (const 4) hL)) (unary_mul' (const 4) hΔ)) ha4
    have hc3 := allWithInput hacc (eta2 (unary_lt' (unary_add' (snd encQ encUnary)
      (hgp.comp (fst encQ encUnary))) (hs.comp (fst encQ encUnary))))
    have hc4 := (computableInPolyTime_isBlockIsoBool r).comp
      ((((((hst.prod hTl).prod (unary_sub' hp0 hL)).prod (unary_add' hq0 hL)).prod hs).prod
        (unary_add' hs hsp)))
    exact ((bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4).ite'
      (listAppend' hacc (cons' hs (const []))) hacc).of_enc_eq fun _ ↦ by
      simp only [stepG, Function.comp_apply, curry2_eq]; rfl
  have hrg := range.comp ((length_list (encList encNat)).comp
    (by fun_prop : ComputableInPolyTime (fun x : GreedyIn ↦ x.1.1.1.1.1.1.bags) encT encBags))
  refine (foldlWith (step := stepG) id' hrg (const (encIn := encT) (encOut := encList encUnary) [])
    hstep hrg.polyBounded_length fun x k _ ↦ ?_).of_enc_eq fun _ ↦ by
    simp only [Function.comp_apply]; rfl
  have hsub : ∀ (l acc : List ℕ) (P : List ℕ → ℕ → Prop) [∀ a s, Decidable (P a s)],
      (l.foldl (fun a s ↦ if P a s then a ++ [s] else a) acc) <+ acc ++ l := by
    intro l; induction l with
    | nil => intro acc _ _; simp
    | cons s ls ih =>
      intro acc P _; simp only [List.foldl_cons]; refine (ih _ P).trans ?_
      split_ifs <;> [simp [List.append_assoc];
        exact List.Sublist.append_left (List.sublist_cons_self s ls) acc]
  exact (length_encList_sublist encUnary (by simpa [stepG] using hsub _ [] _)).trans
    (length_encList_take_le encUnary _ k)

private theorem computableInPolyTime_longestUncutSection :
    ComputableInPolyTime
      (fun x : UncutIn ↦ longestUncutSection x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encRankedState encUnary) encUnary) encUnary)
      (encPair encUnary encUnary) := by
  let encT : UncutIn ↪ List Bool :=
    encPair (encPair (encPair encRankedState encUnary) encUnary) encUnary
  let encTU := encPair encT encUnary; let encTUN := encPair encTU encNat
  have hst : ComputableInPolyTime (fun x : UncutIn ↦ x.1.1.1) encT encRankedState := by fun_prop
  have hV : ComputableInPolyTime (fun x : UncutIn ↦ x.1.1.1.verts) encT (encList encNat) := by
    fun_prop
  have hbags : ComputableInPolyTime (fun x : UncutIn ↦ x.1.1.1.bags) encT encBags := by fun_prop
  have hi0 : ComputableInPolyTime (fun x : UncutIn ↦ x.1.1.2) encT encUnary := by fun_prop
  have ha1 : ComputableInPolyTime (fun x : UncutIn ↦ x.1.2) encT encUnary := by fun_prop
  have ha2 : ComputableInPolyTime (fun x : UncutIn ↦ x.2) encT encUnary := by fun_prop
  have hcuts := filterWithInput (range.comp (unary_sub' ha2 ha1)) <| eta2 <|
    anyWithInput (hV.comp (fst encT encUnary)) <| eta2 <| by
      have hqst : ComputableInPolyTime (fun q : (UncutIn × ℕ) × ℕ ↦ q.1.1.1.1.1) encTUN
          encRankedState := by fun_prop
      have hqbg : ComputableInPolyTime (fun q : (UncutIn × ℕ) × ℕ ↦ q.1.1.1.1.1.bags) encTUN
          encBags := by fun_prop
      have hqb := unary_add'
        (by fun_prop : ComputableInPolyTime (fun q : (UncutIn × ℕ) × ℕ ↦ q.1.1.1.2) encTUN encUnary)
        (by fun_prop : ComputableInPolyTime (fun q : (UncutIn × ℕ) × ℕ ↦ q.1.2) encTUN encUnary)
      have hu : ComputableInPolyTime (fun q : (UncutIn × ℕ) × ℕ ↦ q.2) encTUN encNat := by fun_prop
      have hqi0 : ComputableInPolyTime (fun q : (UncutIn × ℕ) × ℕ ↦ q.1.1.1.1.2) encTUN
          encUnary := by fun_prop
      exact bool_and' (unary_lt' hqi0 (computableInPolyTime_rankOf.comp (hqst.prod hu)))
        (bool_not.comp (beq (elem_polyTime (listGetDWithInput hqbg hqb []) hu)
          (elem_polyTime (listGetDWithInput hqbg (unary_add' hqb (const 1)) []) hu)))
  have hstarts := cons' ha1 (mapWithInput hcuts <| eta2 <|
    unary_add' (unary_add' (ha1.comp (fst encT encUnary)) (snd encT encUnary)) (const 1))
  have hends := listAppend'
    (mapWithInput hcuts <| eta2 <| unary_add' (ha1.comp (fst encT encUnary)) (snd encT encUnary))
    (cons' ha2 (const (encIn := encT) (encOut := encList encUnary) []))
  have hpairs := (zip encUnary encUnary).comp (hstarts.prod hends)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ if q.1.2 - q.1.1 < q.2.2 - q.2.1 then q.2 else q.1)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair encUnary encUnary) := by fun_prop
  let B (x : UncutIn) : ℕ := 3 * (x.1.2 + x.2 + 2) + 4
  have hB : PolyBounded (fun x : UncutIn ↦ (encT x).length) B :=
    ((PolyBounded.const 3).mul ((ha1.polyBounded.add ha2.polyBounded).add (.const 2))).add
      (.const 4)
  refine (foldl' (step := fun b c : ℕ × ℕ ↦ if b.2 - b.1 < c.2 - c.1 then c else b)
    hpairs (ha1.prod ha1) hstep hB fun x k _ ↦ ?_).of_enc_eq fun x ↦ by
    change encPair encUnary encUnary
      (let isCut (b : ℕ) : Bool := x.1.1.1.verts.any fun u ↦ decide (x.1.1.2 < x.1.1.1.rankOf u) &&
        ((x.1.1.1.bags.getD b []).elem u != (x.1.1.1.bags.getD (b + 1) []).elem u)
       let cuts := (List.range (x.2 - x.1.2)).filter fun d ↦ isCut (x.1.2 + d)
       ((x.1.2 :: cuts.map fun d ↦ x.1.2 + d + 1).zip
         ((cuts.map fun d ↦ x.1.2 + d) ++ [x.2])).foldl
         (fun b c ↦ if b.2 - b.1 < c.2 - c.1 then c else b) (x.1.2, x.1.2)) = _
    simp only [Function.comp_apply, curry2_eq, _root_.bne]
  simp only [Function.comp_apply, curry2_eq]
  have hfold_bd : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ),
      (acc.1 ≤ x.1.2 + x.2 + 1 ∧ acc.2 ≤ x.1.2 + x.2 + 1) →
      (∀ p ∈ l, p.1 ≤ x.1.2 + x.2 + 1 ∧ p.2 ≤ x.1.2 + x.2 + 1) →
      (encPair encUnary encUnary
        (l.foldl (fun b c ↦ if b.2 - b.1 < c.2 - c.1 then c else b) acc)).length ≤ B x := by
    intro l; induction l with
    | nil =>
      intro acc ⟨r1, r2⟩ _
      simp only [List.foldl_nil, length_encPair, encUnary_apply, List.length_replicate]
      dsimp only [B]; omega
    | cons c ls ih =>
      intro acc ha hl; simp only [List.foldl_cons]
      exact ih _ (by split_ifs <;> [exact hl c List.mem_cons_self; exact ha])
        fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
  refine hfold_bd _ _ ⟨by omega, by omega⟩ fun ⟨p1, p2⟩ hp ↦ ?_
  have ⟨h1, h2⟩ := List.of_mem_zip (List.mem_of_mem_take hp)
  refine ⟨?_, ?_⟩
  · rcases List.mem_cons.mp h1 with h | hm
    · omega
    · obtain ⟨d, hd, h⟩ := List.mem_map.mp hm
      have := List.mem_range.mp (List.mem_filter.mp hd).1; omega
  · rcases List.mem_append.mp h2 with hm | hm
    · obtain ⟨d, hd, h⟩ := List.mem_map.mp hm
      have := List.mem_range.mp (List.mem_filter.mp hd).1; omega
    · have := List.mem_singleton.mp hm; omega

/-- For every fixed `r : ℕ`, a single degree-reduction step `reduceDegreeStep r st q` is computable
in deterministic polynomial time on multi-tape Turing machines (with `q` encoded in unary). -/
theorem computableInPolyTime_reduceDegreeStep (r : ℕ) :
    ComputableInPolyTime (fun x : RankedState × ℕ ↦ reduceDegreeStep r x.1 x.2)
      (encPair encRankedState encUnary) encRankedState := by
  let encIn := encPair encRankedState encUnary
  have hst := fst encRankedState encUnary; have hq := snd encRankedState encUnary
  have hV : ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.verts) encIn (encList encNat) := by
    fun_prop
  have hbags : ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.bags) encIn encBags := by
    fun_prop
  have hranks : ComputableInPolyTime (fun x : RankedState × ℕ ↦ x.1.ranks) encIn
      (encList (encPair encNat encUnary)) := by fun_prop
  have hℓ := (length_list (encList encNat)).comp hbags; have hcap := unary_add' hℓ (const 1)
  have hisOver : ComputableInPolyTime (fun p : (RankedState × ℕ) × ℕ ↦
      decide (satMul (p.1.1.bags.length + 1) (3 * r)
        (satDelta r (p.1.1.bags.length + 1) p.1.2 (p.1.1.rankOf p.2 + 1)) <
        p.1.1.bagCountOf p.2)) (encPair encIn encNat) encBool := by
    have hpst := hst.comp (fst encIn encNat); have hpc := hcap.comp (fst encIn encNat)
    have hpq := hq.comp (fst encIn encNat); have hpu := snd encIn encNat
    have hru1 := unary_add' (computableInPolyTime_rankOf.comp (hpst.prod hpu)) (const 1)
    have hd := (computableInPolyTime_satDelta r).comp ((hpc.prod hpq).prod hru1)
    exact unary_lt' (computableInPolyTime_satMul.comp ((hpc.prod (const (3 * r))).prod hd))
      (computableInPolyTime_bagCountOf.comp (hpst.prod hpu))
  let encInU := encPair encIn encUnary
  have hfi := findWithInput (const (encIn := encIn) (encOut := encList encUnary) (List.range r)) <|
    eta2 <| anyWithInput (hV.comp (fst encIn encUnary)) <| eta2 <|
    bool_and' (unary_beq (computableInPolyTime_rankOf.comp
      (((hst.comp (fst encIn encUnary)).comp (fst encInU encNat)).prod (snd encInU encNat)))
      ((snd encIn encUnary).comp (fst encInU encNat)))
      (hisOver.comp (((fst encIn encUnary).comp (fst encInU encNat)).prod (snd encInU encNat)))
  have hi0 := optionGetDWithInput hfi (const 0)
  have hfv := findWithInput hV <| eta2 <| bool_and' (unary_beq
    (computableInPolyTime_rankOf.comp ((hst.comp (fst encIn encNat)).prod (snd encIn encNat)))
    (hi0.comp (fst encIn encNat))) hisOver
  have hv := optionGetDWithInput hfv (const 0)
  have hv' := filterWithInput hV <| eta2 <|
    bool_not.comp (beq (snd encIn encNat) (hv.comp (fst encIn encNat)))
  have hq0_st := encRankedState_mk_polyTime hv'
    (computableInPolyTime_canonicalEdges.comp ((computableInPolyTime_toGraph.comp hst).prod hv'))
    (computableInPolyTime_dedupBags.comp (hv'.prod hbags))
    (filterWithInput hranks <| eta2 <| elem_polyTime
      (hv'.comp (fst encIn (encPair encNat encUnary)))
      ((fst encNat encUnary).comp (snd encIn (encPair encNat encUnary))))
  have hpred_v := eta2 (elem_polyTime
    (listGetDWithInput (hbags.comp (fst encIn encUnary)) (snd encIn encUnary) [])
    (hv.comp (fst encIn encUnary)))
  have ha1 := optionGetDWithInput (findWithInput (range.comp hℓ) hpred_v) (const 0)
  have ha2 := optionGetDWithInput
    (findWithInput ((listReverse encUnary).comp (range.comp hℓ)) hpred_v) (const 0)
  have hsec := computableInPolyTime_longestUncutSection.comp (((hst.prod hi0).prod ha1).prod ha2)
  have ha3 := (fst encUnary encUnary).comp hsec; have ha4 := (snd encUnary encUnary).comp hsec
  have hTl := filterWithInput (listGetDWithInput hbags ha3 []) <| eta2 <| unary_le'
    (hi0.comp (fst encIn encNat))
    (computableInPolyTime_rankOf.comp ((hst.comp (fst encIn encNat)).prod (snd encIn encNat)))
  have hΔ := computableInPolyTime_satMul.comp ((hcap.prod (const (3 * r))).prod
    ((computableInPolyTime_satDelta r).comp ((hcap.prod hq).prod hi0)))
  have h2q := computableInPolyTime_satPow2.comp (hcap.prod hq)
  have hL := computableInPolyTime_satMul.comp ((hcap.prod hΔ).prod (unary_sub' h2q (const 1)))
  have hallP := flatMapWithInput (range.comp hℓ) <| eta2 <| mapWithInput
    (range.comp (hℓ.comp (fst encIn encUnary)))
    (eta2 (((snd encIn encUnary).comp (fst encInU encUnary)).prod (snd encInU encUnary)))
  have hfpq := findWithInput hallP <| eta2 <| by
    have hp0 := (fst encUnary encUnary).comp (snd encIn (encPair encUnary encUnary))
    have hq0 := (snd encUnary encUnary).comp (snd encIn (encPair encUnary encUnary))
    have hx := fst encIn (encPair encUnary encUnary)
    have hxL := hL.comp hx; have hxΔ := hΔ.comp hx
    have h4L := unary_mul' (const 4) hxL; have h4Δ := unary_mul' (const 4) hxΔ
    have hc1 := unary_le' (unary_add' (unary_add' (ha3.comp hx) h4L) h4Δ) hp0
    have hc2 := unary_lt' (unary_add' hp0 (unary_mul' (const 6) hxL)) hq0
    have hc3 := unary_le' (unary_add' (unary_add' hq0 h4L) h4Δ) (ha4.comp hx)
    have hc4 := (computableInPolyTime_isBlockIsoBool r).comp (((((((hst.comp hx).prod
      (hTl.comp hx)).prod (unary_sub' hp0 hxL)).prod (unary_add' hp0 hxL)).prod
      (unary_sub' hq0 hxL)).prod (unary_add' hq0 hxL)))
    have hgs := (computableInPolyTime_greedyIsoStarts r).comp ((((((((hst.comp hx).prod
      (hTl.comp hx)).prod (ha4.comp hx)).prod hxΔ).prod hxL).prod hp0).prod hq0))
    exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4)
      (unary_le' (h2q.comp hx) ((length_list encUnary).comp hgs))
  have hpq := optionGetDWithInput hfpq
    (const (encIn := encIn) (encOut := encPair encUnary encUnary) (0, 0))
  have hsp_st := computableInPolyTime_execSplice.comp
    ((((hst.prod hTl).prod hL).prod ((fst encUnary encUnary).comp hpq)).prod
      ((snd encUnary encUnary).comp hpq))
  have hmain := ((optionIsSome hfi).ite'
    ((optionIsSome hfv).ite'
      ((unary_beq hq (const 0)).ite' hq0_st
        ((optionIsSome hfpq).ite' hsp_st hst))
      hst) hst)
  refine hmain.of_enc_eq fun x ↦ ?_
  let ℓ := x.1.bags.length; let cap := ℓ + 1
  let over (u : ℕ) : Bool :=
    decide (satMul cap (3 * r) (satDelta r cap x.2 (x.1.rankOf u + 1)) < x.1.bagCountOf u)
  change encRankedState
    (match (List.range r).find? fun i ↦ x.1.verts.any fun u ↦ (x.1.rankOf u == i) && over u with
     | none => x.1
     | some i₀ =>
       match x.1.verts.find? fun u ↦ (x.1.rankOf u == i₀) && over u with
       | none => x.1
       | some v =>
         if x.2 == 0 then
           let vs := x.1.verts.filter fun u ↦ u != v
           ⟨vs, canonicalEdges x.1.toGraph vs, dedupBags vs x.1.bags,
            x.1.ranks.filter fun vr ↦ vs.elem vr.1⟩
         else
           let a₁ := ((List.range ℓ).find? fun j ↦ (x.1.bags.getD j []).elem v).getD 0
           let a₂ := ((List.range ℓ).reverse.find? fun j ↦ (x.1.bags.getD j []).elem v).getD 0
           let sec := longestUncutSection x.1 i₀ a₁ a₂
           let Tl := (x.1.bags.getD sec.1 []).filter fun u ↦ decide (i₀ ≤ x.1.rankOf u)
           let Δ := satMul cap (3 * r) (satDelta r cap x.2 i₀); let q2 := satPow2 cap x.2
           let L := satMul cap Δ (q2 - 1)
           match ((List.range ℓ).flatMap fun p₀ ↦ (List.range ℓ).map fun q₀ ↦ (p₀, q₀)).find?
             fun pq ↦ decide (sec.1 + 4 * L + 4 * Δ ≤ pq.1) && decide (pq.1 + 6 * L < pq.2) &&
               decide (pq.2 + 4 * L + 4 * Δ ≤ sec.2) &&
               isBlockIsoBool r x.1 Tl (pq.1 - L) (pq.1 + L) (pq.2 - L) (pq.2 + L) &&
               decide (q2 ≤ (greedyIsoStarts r x.1 Tl sec.2 Δ L pq.1 pq.2).length) with
           | none => x.1
           | some pq => execSplice x.1 Tl L pq.1 pq.2) = _
  dsimp only [ℓ, cap, over]
  simp only [Function.comp_apply, curry2_eq, _root_.bne]
  rcases opt_cases ((List.range r).find? fun i ↦ x.1.verts.any fun u ↦
    (x.1.rankOf u == i) && over u) with hi | ⟨i₀, hi⟩
  · dsimp only [ℓ, cap, over] at hi
    simp only [hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [ℓ, cap, over] at hi
    simp only [hi, Option.isSome_some, Option.getD_some, eq_self, ↓reduceIte]
    rcases opt_cases (x.1.verts.find? fun u ↦ (x.1.rankOf u == i₀) && over u) with hv0 | ⟨v, hv0⟩
    · dsimp only [ℓ, cap, over] at hv0
      simp only [hv0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [ℓ, cap, over] at hv0
      simp only [hv0, Option.isSome_some, Option.getD_some, eq_self, ↓reduceIte]
      by_cases hq0 : (x.2 == 0) = true
      · simp only [hq0, ↓reduceIte]
      · simp only [hq0]
        let a₁ := ((List.range ℓ).find? fun j ↦ (x.1.bags.getD j []).elem v).getD 0
        let a₂ := ((List.range ℓ).reverse.find? fun j ↦ (x.1.bags.getD j []).elem v).getD 0
        let sec := longestUncutSection x.1 i₀ a₁ a₂
        let Tl := (x.1.bags.getD sec.1 []).filter fun u ↦ decide (i₀ ≤ x.1.rankOf u)
        let Δ := satMul cap (3 * r) (satDelta r cap x.2 i₀); let q2 := satPow2 cap x.2
        let L := satMul cap Δ (q2 - 1)
        let gp (pq : ℕ × ℕ) : Bool :=
          decide (sec.1 + 4 * L + 4 * Δ ≤ pq.1) && decide (pq.1 + 6 * L < pq.2) &&
          decide (pq.2 + 4 * L + 4 * Δ ≤ sec.2) &&
          isBlockIsoBool r x.1 Tl (pq.1 - L) (pq.1 + L) (pq.2 - L) (pq.2 + L) &&
          decide (q2 ≤ (greedyIsoStarts r x.1 Tl sec.2 Δ L pq.1 pq.2).length)
        rcases opt_cases (((List.range ℓ).flatMap fun p₀ ↦
          (List.range ℓ).map fun q₀ ↦ (p₀, q₀)).find? gp) with hp | ⟨pq, hp⟩
        · dsimp only [ℓ, cap, a₁, a₂, sec, Tl, Δ, q2, L, gp] at hp
          simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        · dsimp only [ℓ, cap, a₁, a₂, sec, Tl, Δ, q2, L, gp] at hp
          simp only [hp, Option.isSome_some, Option.getD_some, eq_self, ↓reduceIte]

/-- **Main complexity theorem of `kernelizeFromBags`**: for every fixed `bound : ℕ`,
`kernelizeFromBags bound` is computable in deterministic polynomial time on multi-tape Turing
machines (with `q` encoded in unary). -/
theorem computableInPolyTime_kernelizeFromBags (bound : ℕ) :
    ComputableInPolyTime
      (fun x : (Graph × List (List ℕ)) × ℕ ↦ kernelizeFromBags bound x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph encBags) encUnary) encGraph := by
  let In := (Graph × List (List ℕ)) × ℕ
  let encIn : In ↪ List Bool := encPair (encPair encGraph encBags) encUnary
  have hst0 : ComputableInPolyTime (fun x : In ↦ initRankedState bound x.1.1 x.1.2)
      encIn encRankedState :=
    ((computableInPolyTime_initRankedState bound).comp
      (fst (encPair encGraph encBags) encUnary)).of_enc_eq fun _ ↦ by
      simp only [Function.comp_apply]
  have hq : ComputableInPolyTime (fun x : In ↦ x.2) encIn encUnary :=
    snd (encPair encGraph encBags) encUnary
  have hV0 := encRankedState_verts_polyTime hst0; have hB0 := encRankedState_bags_polyTime hst0
  have hR0 := encRankedState_ranks_polyTime hst0
  have hn0 : ComputableInPolyTime
      (fun x : In ↦ (initRankedState bound x.1.1 x.1.2).verts.length) encIn encUnary :=
    ((length_list encNat).comp hV0).of_enc_eq fun _ ↦ by simp only [Function.comp_apply]
  have hb0 := (length_list (encList encNat)).comp hB0
  have hstep' : ComputableInPolyTime
      (fun p : ℕ × RankedState ↦ reduceDegreeStep (2 * bound) p.2 p.1)
      (encPair encUnary encRankedState) encRankedState :=
    ((computableInPolyTime_reduceDegreeStep (2 * bound)).comp
      ((snd encUnary encRankedState).prod (fst encUnary encRankedState))).of_enc_eq
      fun _ ↦ by simp only [Function.comp_apply]
  let sz (x : In) : ℕ :=
    let st₀ := initRankedState bound x.1.1 x.1.2; let eV := (encList encNat st₀.verts).length
    let eE := (st₀.verts.length * st₀.verts.length + 1) * (2 * (3 * eV + 2) + 2)
    let eB := (st₀.bags.length + 1) * (2 * eV + 2)
    let eR := (encList (encPair encNat encUnary) st₀.ranks).length
    16 * (eV + eE + eB + eR + 8)
  have hsz : PolyBounded (fun x : In ↦ (encIn x).length) sz := by
    have pV := hV0.polyBounded_length; have pn := hn0.polyBounded
    have pb := hb0.polyBounded; have pR := hR0.polyBounded_length; dsimp [sz]
    exact (PolyBounded.const 16).mul
      ((((pV.add (((pn.mul pn).add (.const 1)).mul
        (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul pV).add (.const 2))).add
          (.const 2)))).add
        ((pb.add (.const 1)).mul (((PolyBounded.const 2).mul pV).add (.const 2)))).add pR).add
        (.const 8))
  have hiter : ComputableInPolyTime
      (fun x : In ↦
        let st₀ := initRankedState bound x.1.1 x.1.2
        (fun st ↦ reduceDegreeStep (2 * bound) st x.2)^[st₀.verts.length] st₀)
      encIn encRankedState := by
    refine iterateWith (step := fun q st ↦ reduceDegreeStep (2 * bound) st q)
      hq hn0 hst0 hstep' hsz fun x k _ ↦ ?_
    set st₀ := initRankedState bound x.1.1 x.1.2
    have hinv : ∀ m : ℕ,
        let stm := (fun st ↦ reduceDegreeStep (2 * bound) st x.2)^[m] st₀
        stm.verts <+ st₀.verts ∧
        (∀ e ∈ stm.edges, e.1 ∈ st₀.verts ∧ e.2 ∈ st₀.verts) ∧
        stm.edges.length ≤ st₀.verts.length * st₀.verts.length ∧
        (∀ B ∈ stm.bags, B <+ st₀.verts) ∧
        stm.bags.length ≤ st₀.bags.length ∧
        stm.ranks <+ st₀.ranks := by
      intro m; induction m with
      | zero =>
        dsimp only
        refine ⟨List.Sublist.refl _, fun e he ↦ ?_, ?_, fun B hB ↦ ?_, le_rfl,
          List.Sublist.refl _⟩
        · obtain ⟨u, hu, he'⟩ := List.mem_flatMap.mp he
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he'
          exact ⟨hu, (List.mem_filter.mp hw).1⟩
        · have : ∀ l : List ℕ,
              (l.flatMap fun u ↦ (st₀.verts.filter (x.1.1.adjBool u)).map fun w ↦ (u, w)).length ≤
                l.length * st₀.verts.length := by
            intro l; induction l with
            | nil => simp
            | cons u ls ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
              have := List.length_filter_le (x.1.1.adjBool u) st₀.verts; nlinarith
          exact this st₀.verts
        · exact sublist_of_mem_dedupBags hB
      | succ m ih =>
        dsimp only
        rw [Function.iterate_succ_apply']
        exact reduceDegreeStep_size_inv (2 * bound) x.2 st₀.verts st₀.bags.length st₀.ranks _
          ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
    obtain ⟨iV, iE, iEl, iB, iBl, iR⟩ := hinv k
    set stk := (fun st ↦ reduceDegreeStep (2 * bound) st x.2)^[k] st₀
    have hmem_nat {u : ℕ} (hu : u ∈ st₀.verts) :
        (encNat u).length ≤ (encList encNat st₀.verts).length := by
      have := length_encList_sublist encNat (List.singleton_sublist.mpr hu)
      simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
        at this; omega
    have lV := length_encList_sublist encNat iV
    have lE := (length_encList_le_mul (encPair encNat encNat) stk.edges
      (3 * (encList encNat st₀.verts).length + 2) fun e he ↦ by
        obtain ⟨h1, h2⟩ := iE e he; have m1 := hmem_nat h1; have m2 := hmem_nat h2
        simp only [length_encPair]; omega).trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le iEl))
    have lB : (encBags stk.bags).length ≤
        (st₀.bags.length + 1) * (2 * (encList encNat st₀.verts).length + 2) :=
      (length_encList_le_mul (encList encNat) stk.bags
        (encList encNat st₀.verts).length fun B hB ↦ length_encList_sublist encNat (iB B hB)).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le iBl))
    have lR := length_encList_sublist (encPair encNat encUnary) iR
    rw [encRankedState_apply]; simp only [length_encPair]; dsimp [sz]
    dsimp [st₀] at lV lE lB lR; omega
  exact (computableInPolyTime_toGraph.comp hiter).of_enc_eq fun _ ↦ by
    simp only [Function.comp_apply]; rfl

/-- **Main complexity theorem of `kernelizePathwidth`**: for every fixed `p : ℕ`,
`kernelizePathwidth p : Graph × ℕ → Graph` is computable in deterministic polynomial time on
multi-tape Turing machines (with `q` encoded in unary). -/
theorem computableInPolyTime_kernelizePathwidth (p : ℕ) :
    ComputableInPolyTime (fun x : Graph × ℕ ↦ kernelizePathwidth p x.1 x.2)
      (encPair encGraph encUnary) encGraph := by
  have hG := fst encGraph encUnary
  have hbags := (computableInPolyTime_approxPathDecomp p).comp hG
  exact ((computableInPolyTime_kernelizeFromBags (approxBagBound p)).comp
    ((hG.prod hbags).prod (snd encGraph encUnary))).of_enc_eq fun _ ↦ by
    simp only [Function.comp_apply]; rfl

end PolyTime

end Papers.arxiv_2210_09899

