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

public import Papers.arxiv_2210_17139.NestedSequent

/-!
# Nested-Labeled Round-Trip Translations and Fixed-Root Tree Derivations

Formalizes Section 5 round-trip translation identities, Examples 4 and 5, and Lemma 11
(`lem:labeled-tree-derivations`, including the disconnected-seriality counterexample and connected
pruning repair) of Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural
Refinement"* (`arXiv:2210.17139v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.RelatesNestedTree.unique`,
  `Papers.arxiv_2210_17139.toNestedSeq_toLabeledTree`,
  `Papers.arxiv_2210_17139.exists_relatesNestedTree`,
  `Papers.arxiv_2210_17139.relatesNestedTree_toNestedSeq`: Round-trip translation identities
  between full nested sequents and labeled tree sequents.
* `Papers.arxiv_2210_17139.example4_relates`,
  `Papers.arxiv_2210_17139.example5_toNestedSeq`: Worked translation examples (`body-5.tex:231`,
  `body-5.tex:249`).
* `Papers.arxiv_2210_17139.RCalcTreeDerivAt`,
  `Papers.arxiv_2210_17139.lemma11_disconnected_serD_counterexample`,
  `Papers.arxiv_2210_17139.rcalcTreeDerivLe_of_derivAt`,
  `Papers.arxiv_2210_17139.rcalcTreeDerivAt_of_no_ser`: Fixed-root labeled tree derivations,
  disconnected-seriality counterexample, and height-nonincreasing connected-pruning repair.

## Source correspondence

* Examples & round-trip (`body-5.tex:202-253`) -> `RelatesNestedTree.unique`,
  `toNestedSeq_toLabeledTree`, `exists_relatesNestedTree`, `relatesNestedTree_toNestedSeq`,
  `example4_relates`, `example5_toNestedSeq`
* `lem:labeled-tree-derivations` (`body-5.tex:256-262`) -> `RCalcTreeDerivAt`,
  `RCalcTreeDerivAt.toDerivAt`, `RCalcTreeDerivAt.isLabeledTreeSeq`,
  `lemma11_disconnected_serD_counterexample`, `rcalcTreeDerivLe_of_derivAt`,
  `rcalcTreeDerivAt_of_no_ser`

## Formalization Notes

In `lem:labeled-tree-derivations` (`body-5.tex:256-262`), when $(D_x) \in \mathcal{A}$, a
bottom-up $(d_x)$ step can introduce a disconnected fresh edge $w R_x u$ outside the root tree
(`lemma11_disconnected_serD_counterexample`); pruning disconnected components yields a fixed-root
labeled tree derivation without increasing height (`rcalcTreeDerivLe_of_derivAt`), and without
seriality axioms every derivation is already a fixed-root tree derivation
(`rcalcTreeDerivAt_of_no_ser`). See `README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2210_17139

@[simp] private theorem labels_mk {L P α : Type*} (R : Multiset (RelAtom L α))
    (Γ : Multiset (LabeledFormula L P α)) (q : L) (C : Formula P α) :
    (LabeledSequent.mk R Γ q C).labels = labelsRel R ∪ labelsCtx Γ ∪ {q} := rfl
/-- Labels occurring in a singleton relational multiset `{a}`. -/
@[simp] theorem labelsRel_singleton {L α : Type*} (a : RelAtom L α) :
    labelsRel ({a} : Multiset (RelAtom L α)) = {a.src, a.tgt} := by
  rw [← Multiset.cons_zero, labelsRel_cons, labelsRel_zero, Set.union_empty]
@[simp] private theorem labelsCtx_singleton {L P α : Type*} (lf : LabeledFormula L P α) :
    labelsCtx ({lf} : Multiset (LabeledFormula L P α)) = {lf.label} := by
  rw [← Multiset.cons_zero, labelsCtx_cons, labelsCtx_zero, Set.union_empty]
@[simp] private theorem fillFull_hole_here {P α : Type*} (Δ₀ Δ : LHSSeq P α) (A : Formula P α) :
    (OutputCtx.hole Δ₀).fillFull (.here Δ A) = .here (Δ₀ + Δ) A := rfl
@[simp] private theorem fillFull_hole_step {P α : Type*} (Δ₀ Δ : LHSSeq P α) (x : ModalChar α)
    (S : FullSeq P α) : (OutputCtx.hole Δ₀).fillFull (.step Δ x S) = .step (Δ₀ + Δ) x S := rfl
@[simp] private theorem fillLHS_hole {P α : Type*} (Δ₀ Δ : LHSSeq P α) :
    (OutputCtx.hole Δ₀).fillLHS Δ = Δ₀ + Δ := rfl
@[simp] private theorem relAtom_mapLabel {L L' α : Type*} (f : L → L') (s : L) (x : ModalChar α)
    (t : L) : RelAtom.mapLabel f ⟨s, x, t⟩ = ⟨f s, x, f t⟩ := rfl
@[simp] private theorem lf_mapLabel {L L' P α : Type*} (f : L → L') (w : L) (A : Formula P α) :
    LabeledFormula.mapLabel f ⟨w, A⟩ = ⟨f w, A⟩ := rfl
@[simp] private theorem seq_mapLabel {L L' P α : Type*} (f : L → L') (R : Multiset (RelAtom L α))
    (Γ : Multiset (LabeledFormula L P α)) (q : L) (C : Formula P α) :
    LabeledSequent.mapLabel f ⟨R, Γ, q, C⟩ =
      ⟨R.map (RelAtom.mapLabel f), Γ.map (LabeledFormula.mapLabel f), f q, C⟩ := rfl
@[simp] private theorem seq_subst {L P α : Type*} [DecidableEq L] (u v : L)
    (Λ : LabeledSequent L P α) : Λ.subst u v = Λ.mapLabel (substLabel u v) := rfl
@[simp] private theorem substLabel_apply {L : Type*} [DecidableEq L] (u v z : L) :
    substLabel u v z = if z = v then u else z := rfl
@[simp] private theorem propGraph_edges {L α : Type*} (R : Multiset (RelAtom L α)) :
    (propGraph R).edges =
      {e | ∃ r ∈ R, e = (r.src, r.char, r.tgt) ∨ e = (r.tgt, r.char.conv, r.src)} := rfl

/-- `RelatesNestedTree` uniquely determines the nested sequent from the labeled tree sequent. -/
theorem RelatesNestedTree.unique {L P α : Type*} {w : L} {S₁ S₂ : FullSeq P α}
    {Λ : LabeledSequent L P α} (h₁ : RelatesNestedTree w S₁ Λ)
    (h₂ : RelatesNestedTree w S₂ Λ) : S₁ = S₂ := by
  rw [← toNestedSeq_eq_of_relatesNestedTree h₁, ← toNestedSeq_eq_of_relatesNestedTree h₂]
/-- Round-trip identity $\mathfrak{N}_w(\mathfrak{L}_w(\Sigma)) = \Sigma$ for nested sequents. -/
@[simp] theorem toNestedSeq_toLabeledTree {L P α : Type*} [Infinite L] (w : L) (S : FullSeq P α) :
    toNestedSeq w (toLabeledTree w S) = S :=
  toNestedSeq_eq_of_relatesNestedTree (relatesNestedTree_toLabeledTree w S)
/-- Relational translation $\mathfrak{L}_w$ on
$p \supset q^\circ, (b)[p^\bullet, (\overline{c})[[a]p^\bullet]]$. -/
theorem example4_relates {L P α : Type*} {w v u : L} (p q : P) (a b c : α)
    (hv : v ≠ w) (huv : u ≠ v) (huw : u ≠ w) :
    RelatesNestedTree w (.here (.nest (.fwd b)
      (.inp (.atom p) + .nest (.bwd c) (.inp ((Formula.atom p).box (.fwd a)))))
      ((Formula.atom p).imp (.atom q)))
      ⟨⟨w, .fwd b, v⟩ ::ₘ {⟨v, .bwd c, u⟩}, ⟨v, .atom p⟩ ::ₘ {⟨u, (Formula.atom p).box (.fwd a)⟩},
        w, (Formula.atom p).imp (.atom q)⟩ := by
  refine .here (.nest hv (fun hm => ?_) (by
    simpa using RelatesLHSTree.add (.inp v (.atom p))
      (.nest huv (labelsRel_zero (L := L) (α := α) ▸ Set.notMem_empty v)
        (.inp u ((Formula.atom p).box (.fwd a)))) (by simp)))
  rcases (by simpa using hm : w = v ∨ w = u) with rfl | rfl <;> [exact hv rfl; exact huw rfl]
/-- Inverse translation $\mathfrak{N}_w$ on
$w R_b v, v R_{\overline{c}} u, v : p, u : [a]p \vdash w : p \supset q$. -/
theorem example5_toNestedSeq {L P α : Type*} {w v u : L} (p q : P) (a b c : α)
    (hv : v ≠ w) (huv : u ≠ v) (huw : u ≠ w) :
    toNestedSeq w ⟨⟨w, .fwd b, v⟩ ::ₘ {⟨v, .bwd c, u⟩},
      ⟨v, .atom p⟩ ::ₘ {⟨u, (Formula.atom p).box (.fwd a)⟩}, w, (Formula.atom p).imp (.atom q)⟩ =
    .here (.nest (.fwd b) (.inp (.atom p) + .nest (.bwd c) (.inp ((Formula.atom p).box (.fwd a)))))
      ((Formula.atom p).imp (.atom q)) :=
  toNestedSeq_eq_of_relatesNestedTree (example4_relates p q a b c hv huv huw)

private theorem exists_relatesLHS_zero {L P α : Type*} {v : L}
    {Γ : Multiset (LabeledFormula L P α)} (hΓ : labelsCtx Γ ⊆ {v}) :
    ∃ Δ, RelatesLHSTree v Δ 0 Γ := by
  induction Γ using Multiset.induction_on with
  | empty => exact ⟨0, .zero v⟩
  | cons lf Γ' ih =>
    have hlf : lf.label = v := Set.mem_singleton_iff.mp (hΓ (by simp))
    rcases ih (fun z hz => hΓ (by simp [hz])) with ⟨Δ', h'⟩
    cases lf; dsimp only at hlf; subst hlf
    exact ⟨.inp _ + Δ', by simpa using RelatesLHSTree.add (.inp _ _) h' (by simp)⟩
private theorem disj_cons_leaf {L α : Type*} {v w u : L} (x : ModalChar α)
    {R₁ R₂ : Multiset (RelAtom L α)} (hd : Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂ \ {v}))
    (hw : w ∈ insert v (labelsRel R₁)) (hu₂ : u ∉ insert v (labelsRel R₂)) :
    Disjoint (labelsRel (⟨w, x, u⟩ ::ₘ R₁) \ {v}) (labelsRel R₂ \ {v}) :=
  Set.disjoint_left.mpr fun q ⟨hqc, hqv⟩ hq₂ => by
    rcases (by simpa [or_assoc] using hqc : q = w ∨ q = u ∨ q ∈ labelsRel R₁) with rfl | rfl | hq₁
    exacts [(Set.mem_insert_iff.mp hw).elim hqv fun hw₁ => Set.disjoint_left.mp hd ⟨hw₁, hqv⟩ hq₂,
      hu₂ (Set.mem_insert_of_mem _ hq₂.1), Set.disjoint_left.mp hd ⟨hq₁, hqv⟩ hq₂]
private theorem relatesLHS_attach_leaf {L P α : Type*} {v w u : L} {x : ModalChar α}
    {Δ Δ_u : LHSSeq P α} {R : Multiset (RelAtom L α)} {Γ Γ_u : Multiset (LabeledFormula L P α)}
    (hL : RelatesLHSTree v Δ R Γ) (hw : w ∈ insert v (labelsRel R))
    (hu : u ∉ insert v (labelsRel R)) (huL : RelatesLHSTree u Δ_u 0 Γ_u) :
    ∃ Δ', RelatesLHSTree v Δ' (⟨w, x, u⟩ ::ₘ R) (Γ + Γ_u) := by
  induction hL with
  | zero v =>
    rcases (by simpa using hw : w = v) with rfl
    refine ⟨.nest x Δ_u, ?_⟩
    simpa using RelatesLHSTree.nest (x := x) (fun e => hu (by simp [e])) (by simp) huL
  | inp v A =>
    rcases (by simpa using hw : w = v) with rfl
    have hn : RelatesLHSTree w (.nest x Δ_u) {⟨w, x, u⟩} Γ_u := by
      simpa using RelatesLHSTree.nest (x := x) (fun e => hu (by simp [e])) (by simp) huL
    exact ⟨.inp A + .nest x Δ_u, by simpa using RelatesLHSTree.add (.inp w A) hn (by simp)⟩
  | @nest v z y Δ₁ R₁ Γ₁ hzv hvR h₁ ih =>
    rcases (by simpa [or_assoc] using hw : w = v ∨ w ∈ insert z (labelsRel R₁)) with rfl | hw₁
    · have hd := disj_cons_leaf x (R₁ := 0) (by simp) (Set.mem_insert _ _) hu
      refine ⟨.nest x Δ_u + .nest y Δ₁, ?_⟩
      rw [← zero_add (⟨w, y, z⟩ ::ₘ R₁), ← Multiset.cons_add, add_comm Γ₁ Γ_u]
      exact .add (.nest (x := x) (fun e => hu (by simp [e])) (by simp) huL) (.nest hzv hvR h₁)
        (by simpa using hd)
    · rcases ih hw₁ (fun m => hu (by rcases Set.mem_insert_iff.mp m with rfl | m <;> simp [*]))
        with ⟨Δ₁', h₁'⟩
      have hwv : w ≠ v := fun e => (Set.mem_insert_iff.mp (e ▸ hw₁)).elim hzv.symm hvR
      refine ⟨.nest y Δ₁', ?_⟩; rw [Multiset.cons_swap]
      exact .nest hzv (fun m => by
        rcases (by simpa [or_assoc] using m : v = w ∨ v = u ∨ v ∈ labelsRel R₁) with rfl | rfl | m
        exacts [hwv rfl, hu (Set.mem_insert _ _), hvR m]) h₁'
  | @add v Δ₁ Δ₂ R₁ R₂ Γ₁ Γ₂ h₁ h₂ hd ih₁ ih₂ =>
    have hu₁ : u ∉ insert v (labelsRel R₁) := fun m =>
      hu ((Set.mem_insert_iff.mp m).elim (· ▸ Set.mem_insert _ _) fun h => by simp [h])
    have hu₂ : u ∉ insert v (labelsRel R₂) := fun m =>
      hu ((Set.mem_insert_iff.mp m).elim (· ▸ Set.mem_insert _ _) fun h => by simp [h])
    rcases (by simpa [or_assoc] using hw : w ∈ insert v (labelsRel R₁) ∨ w ∈ labelsRel R₂) with
      hw₁ | hw₂
    · rcases ih₁ hw₁ hu₁ with ⟨Δ₁', h₁'⟩
      exact ⟨Δ₁' + Δ₂, by simpa [add_right_comm Γ₁ Γ_u Γ₂] using
        RelatesLHSTree.add h₁' h₂ (disj_cons_leaf x hd hw₁ hu₂)⟩
    · rcases ih₂ (Set.mem_insert_of_mem _ hw₂) hu₂ with ⟨Δ₂', h₂'⟩
      exact ⟨Δ₁ + Δ₂', by simpa [add_assoc] using
        RelatesLHSTree.add h₁ h₂' (disj_cons_leaf x hd.symm (Set.mem_insert_of_mem _ hw₂) hu₁).symm⟩
private theorem exists_relatesLHSTree {L P α : Type*} {r : L} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} (hR : IsRelTree r R)
    (hΓ : labelsCtx Γ ⊆ insert r (labelsRel R)) : ∃ Δ, RelatesLHSTree r Δ R Γ := by
  classical
  induction hR generalizing Γ with
  | empty => exact exists_relatesLHS_zero (by simpa using hΓ)
  | @addLeaf R' w u x _ hw hu ih =>
    let Γ_r := Γ.filter fun lf => lf.label ≠ u; let Γ_u := Γ.filter fun lf => lf.label = u
    have hsplit : Γ_r + Γ_u = Γ := by rw [add_comm]; exact Multiset.filter_add_not _ Γ
    rcases ih (Γ := Γ_r) (fun z ⟨lf, hlf, hz⟩ => by
      rcases (by simpa [or_assoc] using hΓ ⟨lf, (Multiset.mem_filter.mp hlf).1, hz⟩ :
          z = r ∨ z = w ∨ z = u ∨ z ∈ labelsRel R') with rfl | rfl | rfl | hm'
      exacts [Set.mem_insert _ _, hw, False.elim ((Multiset.mem_filter.mp hlf).2 hz.symm),
        Set.mem_insert_of_mem _ hm']) with ⟨Δ_r, hLr⟩
    rcases exists_relatesLHS_zero (v := u) (Γ := Γ_u) (fun z ⟨lf, hlf, hz⟩ =>
      Set.mem_singleton_iff.mpr (hz.trans (Multiset.mem_filter.mp hlf).2)) with ⟨Δ_u, hLu⟩
    rcases relatesLHS_attach_leaf hLr hw hu hLu with ⟨Δ, hL⟩; exact ⟨Δ, hsplit ▸ hL⟩
private theorem RelatesNestedTree.addLHSLeft {L P α : Type*} {v : L} {Δ₀ : LHSSeq P α}
    {S : FullSeq P α} {R₀ : Multiset (RelAtom L α)} {Γ₀ : Multiset (LabeledFormula L P α)}
    {Λ : LabeledSequent L P α} (h₀ : RelatesLHSTree v Δ₀ R₀ Γ₀) (hS : RelatesNestedTree v S Λ)
    (hd : Disjoint (labelsRel R₀ \ {v}) (labelsRel Λ.rels \ {v})) :
    RelatesNestedTree v ((OutputCtx.hole Δ₀).fillFull S) ⟨R₀ + Λ.rels, Γ₀ + Λ.ctx,
      Λ.conclLabel, Λ.conclForm⟩ := by
  cases hS with
  | here hL => exact .here (.add h₀ hL hd)
  | @step _ z u Δ₁ x S₂ R₁ R₂ Γ₁ Γ₂ A hL₁ hN₂ hzv hvR₂ hd₁₂ =>
    have hd₀₁ : Disjoint (labelsRel R₀ \ {v}) (labelsRel R₁ \ {v}) :=
      Set.disjoint_left.mpr fun q hq₀ hq₁ => Set.disjoint_left.mp hd hq₀ ⟨by simp [hq₁.1], hq₁.2⟩
    have hd' : Disjoint (labelsRel (R₀ + R₁) \ {v}) (insert z (labelsRel R₂)) :=
      Set.disjoint_left.mpr fun q ⟨hq₀₁, hqv⟩ hqz => (labelsRel_add R₀ R₁ ▸ hq₀₁).elim
        (fun hq₀ => Set.disjoint_left.mp hd ⟨hq₀, hqv⟩
          ⟨by rcases Set.mem_insert_iff.mp hqz with rfl | h <;> simp [*], hqv⟩)
        fun hq₁ => Set.disjoint_left.mp hd₁₂ ⟨hq₁, hqv⟩ hqz
    simpa [Multiset.add_cons, add_assoc] using
      RelatesNestedTree.step (.add h₀ hL₁ hd₀₁) hN₂ hzv hvR₂ hd'
private theorem placeOut_relatesLHS {L P α : Type*} {v q : L} {Δ : LHSSeq P α}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} (C : Formula P α)
    (hL : RelatesLHSTree v Δ R Γ) (hq : q ∈ insert v (labelsRel R)) :
    ∃ S, S.prune = Δ ∧ RelatesNestedTree v S ⟨R, Γ, q, C⟩ := by
  induction hL with
  | zero v => rcases (by simpa using hq : q = v) with rfl; exact ⟨.here 0 C, rfl, .here (.zero q)⟩
  | inp v A =>
    rcases (by simpa using hq : q = v) with rfl; exact ⟨.here (.inp A) C, rfl, .here (.inp q A)⟩
  | @nest v z x Δ₁ R₁ Γ₁ hzv hvR h₁ ih =>
    rcases (by simpa [or_assoc] using hq : q = v ∨ q ∈ insert z (labelsRel R₁)) with rfl | hq₁
    · exact ⟨.here (.nest x Δ₁) C, rfl, .here (.nest hzv hvR h₁)⟩
    · rcases ih hq₁ with ⟨S₁, hp₁, hS₁⟩
      exact ⟨.step 0 x S₁, by simp [hp₁],
        by simpa using RelatesNestedTree.step (.zero v) hS₁ hzv hvR (by simp)⟩
  | @add v Δ₁ Δ₂ R₁ R₂ Γ₁ Γ₂ h₁ h₂ hd ih₁ ih₂ =>
    rcases (by simpa [or_assoc] using hq : q ∈ insert v (labelsRel R₁) ∨ q ∈ labelsRel R₂) with
      hq₁ | hq₂
    · rcases ih₁ hq₁ with ⟨S₁, hp₁, hS₁⟩
      exact ⟨(OutputCtx.hole Δ₂).fillFull S₁, by simp [hp₁, add_comm],
        by simpa [add_comm R₂ R₁, add_comm Γ₂ Γ₁] using hS₁.addLHSLeft h₂ hd.symm⟩
    · rcases ih₂ (Set.mem_insert_of_mem _ hq₂) with ⟨S₂, hp₂, hS₂⟩
      exact ⟨(OutputCtx.hole Δ₁).fillFull S₂, by simp [hp₂], hS₂.addLHSLeft h₁ hd⟩
/-- Every labeled tree sequent rooted at $w$ relates to some full nested sequent. -/
theorem exists_relatesNestedTree {L P α : Type*} {w : L} {Λ : LabeledSequent L P α}
    (hT : IsLabeledTreeSeq w Λ) : ∃ S, RelatesNestedTree w S Λ := by
  rcases Λ with ⟨R, Γ, q, C⟩
  rcases exists_relatesLHSTree hT.relTree (fun z hz => hT.labels_sub (Or.inl (Or.inr hz))) with
    ⟨Δ, hL⟩
  rcases placeOut_relatesLHS C hL (hT.labels_sub (Or.inr rfl)) with ⟨S, _, hS⟩; exact ⟨S, hS⟩
/-- For every labeled tree sequent $\Lambda$ at root $w$, `toNestedSeq w Λ` relates to $\Lambda$. -/
theorem relatesNestedTree_toNestedSeq {L P α : Type*} {w : L} {Λ : LabeledSequent L P α}
    (hT : IsLabeledTreeSeq w Λ) : RelatesNestedTree w (toNestedSeq w Λ) Λ := by
  rcases exists_relatesNestedTree hT with ⟨S, hS⟩; rwa [toNestedSeq_eq_of_relatesNestedTree hS]

private def rootInps {P α : Type*} : LHSSeq P α →+ Multiset (Formula P α) :=
  LHSSeq.fold (fun A => {A}) (fun _ _ => 0)
private def rootNests {P α : Type*} : LHSSeq P α →+ Multiset (ModalChar α × LHSSeq P α) :=
  LHSSeq.fold (fun _ => 0) (fun x sub => {(x, sub)})
private def rebuildLHS {P α : Type*} (I : Multiset (Formula P α))
    (N : Multiset (ModalChar α × LHSSeq P α)) : LHSSeq P α :=
  (I.map LHSSeq.inp).sum + (N.map fun p => LHSSeq.nest p.1 p.2).sum
private theorem rebuildLHS_root {P α : Type*} (Δ : LHSSeq P α) :
    rebuildLHS (rootInps Δ) (rootNests Δ) = Δ := by
  refine LHSSeq.induction_on (motive := fun d => rebuildLHS (rootInps d) (rootNests d) = d) Δ
    (by simp [rebuildLHS]) (fun A => by simp [rebuildLHS, rootInps, rootNests])
    (fun x s _ => by simp [rebuildLHS, rootInps, rootNests]) fun d₁ d₂ ih₁ ih₂ => ?_
  simp only [rebuildLHS] at ih₁ ih₂; simp only [rebuildLHS, map_add, Multiset.map_add,
    Multiset.sum_add]; exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) ih₁ ih₂)
private theorem mset_add_eq_zero {β : Type*} {M N : Multiset β} (h : M + N = 0) :
    M = 0 ∧ N = 0 := ⟨Multiset.eq_zero_of_subset_zero fun x hx => by simp [← h, hx],
  Multiset.eq_zero_of_subset_zero fun x hx => by simp [← h, hx]⟩
private theorem mset_add_eq_singleton {β : Type*} {M N : Multiset β} {a : β}
    (h : M + N = {a}) : (M = {a} ∧ N = 0) ∨ (M = 0 ∧ N = {a}) := by
  induction M using Multiset.induction_on with
  | empty => exact Or.inr ⟨rfl, by simpa using h⟩
  | cons b M' _ =>
    rw [Multiset.cons_add] at h
    have hb : b = a := by simpa using (congrArg (b ∈ ·) h).mp (Multiset.mem_cons_self _ _)
    subst hb; rcases mset_add_eq_zero ((Multiset.cons_inj_right b).mp (by simpa using h)) with
      ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
private theorem multiset_add_eq_add {β : Type*} {M₁ M₂ N₁ N₂ : Multiset β}
    (h : M₁ + M₂ = N₁ + N₂) :
    ∃ A B C D, M₁ = A + B ∧ M₂ = C + D ∧ N₁ = A + C ∧ N₂ = B + D := by
  classical
  induction M₁ using Multiset.induction_on generalizing N₁ N₂ with
  | empty =>
    exact ⟨0, 0, N₁, N₂, rfl, (zero_add M₂).symm.trans h, (zero_add N₁).symm, (zero_add N₂).symm⟩
  | cons a M₁' ih =>
    rcases Multiset.mem_add.mp (h ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self a M₁')))
      with ha₁ | ha₂
    · have h' : M₁' + M₂ = N₁.erase a + N₂ := (Multiset.cons_inj_right a).mp <| by
        calc a ::ₘ (M₁' + M₂) = a ::ₘ M₁' + M₂ := (Multiset.cons_add a M₁' M₂).symm
          _ = a ::ₘ N₁.erase a + N₂ := by rw [h, Multiset.cons_erase ha₁]
          _ = a ::ₘ (N₁.erase a + N₂) := Multiset.cons_add _ _ _
      rcases ih h' with ⟨A, B, C, D, rfl, rfl, hAC, hBD⟩
      exact ⟨a ::ₘ A, B, C, D, by simp, rfl,
        by rw [← Multiset.cons_erase ha₁, hAC, Multiset.cons_add], hBD⟩
    · have h' : M₁' + M₂ = N₁ + N₂.erase a := (Multiset.cons_inj_right a).mp <| by
        calc a ::ₘ (M₁' + M₂) = a ::ₘ M₁' + M₂ := (Multiset.cons_add a M₁' M₂).symm
          _ = N₁ + a ::ₘ N₂.erase a := by rw [h, Multiset.cons_erase ha₂]
          _ = a ::ₘ (N₁ + N₂.erase a) := by rw [Multiset.add_cons]
      rcases ih h' with ⟨A, B, C, D, rfl, rfl, hAC, hBD⟩
      exact ⟨A, a ::ₘ B, C, D, by simp, rfl, hAC,
        by rw [← Multiset.cons_erase ha₂, hBD, Multiset.cons_add]⟩
private theorem relatesLHS_zero_of_roots {L P α : Type*} {v : L} {Δ : LHSSeq P α}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    (h : RelatesLHSTree v Δ R Γ) (hI : rootInps Δ = 0) (hN : rootNests Δ = 0) : R = 0 ∧ Γ = 0 := by
  induction h with
  | zero => exact ⟨rfl, rfl⟩
  | inp => simp [rootInps] at hI
  | nest => simp [rootNests] at hN
  | add _ _ _ ih₁ ih₂ =>
    rcases mset_add_eq_zero (by simpa using hI) with ⟨hI₁, hI₂⟩
    rcases mset_add_eq_zero (by simpa using hN) with ⟨hN₁, hN₂⟩
    rcases ih₁ hI₁ hN₁ with ⟨rfl, rfl⟩; rcases ih₂ hI₂ hN₂ with ⟨rfl, rfl⟩; simp
private theorem relatesLHS_inp_of_roots {L P α : Type*} {v : L} {Δ : LHSSeq P α} {A : Formula P α}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    (h : RelatesLHSTree v Δ R Γ) (hI : rootInps Δ = {A}) (hN : rootNests Δ = 0) :
    R = 0 ∧ Γ = {⟨v, A⟩} := by
  induction h with
  | zero => simp [rootInps] at hI
  | nest => simp [rootNests] at hN
  | inp _ B =>
    simp only [rootInps, LHSSeq.fold_inp, Multiset.singleton_inj] at hI; subst hI; exact ⟨rfl, rfl⟩
  | add h₁ h₂ _ ih₁ ih₂ =>
    rcases mset_add_eq_zero (by simpa using hN) with ⟨hN₁, hN₂⟩
    rcases mset_add_eq_singleton (by simpa using hI) with ⟨hI₁, hI₂⟩ | ⟨hI₁, hI₂⟩
    · rcases relatesLHS_zero_of_roots h₂ hI₂ hN₂ with ⟨rfl, rfl⟩
      rcases ih₁ hI₁ hN₁ with ⟨rfl, rfl⟩; simp
    · rcases relatesLHS_zero_of_roots h₁ hI₁ hN₁ with ⟨rfl, rfl⟩
      rcases ih₂ hI₂ hN₂ with ⟨rfl, rfl⟩; simp
private theorem relatesLHS_nest_of_roots {L P α : Type*} {v : L} {Δ Δ₀ : LHSSeq P α}
    {x : ModalChar α} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    (h : RelatesLHSTree v Δ R Γ) (hI : rootInps Δ = 0) (hN : rootNests Δ = {(x, Δ₀)}) :
    ∃ z R₁, z ≠ v ∧ v ∉ labelsRel R₁ ∧ R = ⟨v, x, z⟩ ::ₘ R₁ ∧ RelatesLHSTree z Δ₀ R₁ Γ := by
  induction h with
  | zero | inp => simp [rootNests] at hN
  | @nest _ z y _ R₁ _ hzv hvR h₁ =>
    simp only [rootNests, LHSSeq.fold_nest, Multiset.singleton_inj, Prod.mk.injEq] at hN
    rcases hN with ⟨rfl, rfl⟩; exact ⟨z, R₁, hzv, hvR, rfl, h₁⟩
  | add h₁ h₂ _ ih₁ ih₂ =>
    rcases mset_add_eq_zero (by simpa using hI) with ⟨hI₁, hI₂⟩
    rcases mset_add_eq_singleton (by simpa using hN) with ⟨hN₁, hN₂⟩ | ⟨hN₁, hN₂⟩
    · rcases relatesLHS_zero_of_roots h₂ hI₂ hN₂ with ⟨rfl, rfl⟩
      rcases ih₁ hI₁ hN₁ with ⟨z, R', hz, hv, rfl, h'⟩
      exact ⟨z, R', hz, hv, by simp, by simpa using h'⟩
    · rcases relatesLHS_zero_of_roots h₁ hI₁ hN₁ with ⟨rfl, rfl⟩
      rcases ih₂ hI₂ hN₂ with ⟨z, R', hz, hv, rfl, h'⟩
      exact ⟨z, R', hz, hv, by simp, by simpa using h'⟩
private theorem relatesLHS_add_of_roots {L P α : Type*} {v : L} {Δ Δ₁ Δ₂ : LHSSeq P α}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    (h : RelatesLHSTree v Δ R Γ) (hd_eq : Δ₁ + Δ₂ = Δ) :
    ∃ R₁ R₂ Γ₁ Γ₂, R = R₁ + R₂ ∧ Γ = Γ₁ + Γ₂ ∧
      Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂ \ {v}) ∧
      RelatesLHSTree v Δ₁ R₁ Γ₁ ∧ RelatesLHSTree v Δ₂ R₂ Γ₂ := by
  have mkEq : ∀ (X : LHSSeq P α) A₁ A₂ B₁ B₂, rootInps X = A₁ + A₂ → rootNests X = B₁ + B₂ →
      rebuildLHS A₁ B₁ + rebuildLHS A₂ B₂ = X := fun X A₁ A₂ B₁ B₂ hA hB => by
    have hr := rebuildLHS_root X; rw [hA, hB] at hr
    simpa [rebuildLHS, Multiset.map_add, Multiset.sum_add, add_add_add_comm] using hr
  have eqZ : ∀ (X : LHSSeq P α), rootInps X = 0 → rootNests X = 0 → X = 0 := fun X hA hB => by
    rw [← rebuildLHS_root X, hA, hB]; simp [rebuildLHS]
  induction h generalizing Δ₁ Δ₂ with
  | zero u =>
    rcases mset_add_eq_zero (by simpa using congrArg rootInps hd_eq) with ⟨hI₁, hI₂⟩
    rcases mset_add_eq_zero (by simpa using congrArg rootNests hd_eq) with ⟨hN₁, hN₂⟩
    rw [eqZ Δ₁ hI₁ hN₁, eqZ Δ₂ hI₂ hN₂]
    exact ⟨0, 0, 0, 0, by simp, by simp, by simp, .zero u, .zero u⟩
  | inp u A =>
    rcases mset_add_eq_zero (by simpa [rootNests] using congrArg rootNests hd_eq) with ⟨hN₁, hN₂⟩
    rcases mset_add_eq_singleton (by simpa [rootInps] using congrArg rootInps hd_eq) with
      ⟨hI₁, hI₂⟩ | ⟨hI₁, hI₂⟩
    · have z₂ := eqZ Δ₂ hI₂ hN₂; subst z₂; simp only [add_zero] at hd_eq; subst hd_eq
      exact ⟨0, 0, {⟨u, A⟩}, 0, by simp, by simp, by simp, .inp u A, .zero u⟩
    · have z₁ := eqZ Δ₁ hI₁ hN₁; subst z₁; simp only [zero_add] at hd_eq; subst hd_eq
      exact ⟨0, 0, 0, {⟨u, A⟩}, by simp, by simp, by simp, .zero u, .inp u A⟩
  | @nest u z x Δ' R' Γ' hzu huR h' =>
    rcases mset_add_eq_zero (by simpa [rootInps] using congrArg rootInps hd_eq) with ⟨hI₁, hI₂⟩
    rcases mset_add_eq_singleton (by simpa [rootNests] using congrArg rootNests hd_eq) with
      ⟨hN₁, hN₂⟩ | ⟨hN₁, hN₂⟩
    · have z₂ := eqZ Δ₂ hI₂ hN₂; subst z₂; simp only [add_zero] at hd_eq; subst hd_eq
      exact ⟨⟨u, x, z⟩ ::ₘ R', 0, Γ', 0, by simp, by simp, by simp, .nest hzu huR h', .zero u⟩
    · have z₁ := eqZ Δ₁ hI₁ hN₁; subst z₁; simp only [zero_add] at hd_eq; subst hd_eq
      exact ⟨0, ⟨u, x, z⟩ ::ₘ R', 0, Γ', by simp, by simp, by simp, .zero u, .nest hzu huR h'⟩
  | @add u Da Db Ra Rb Γa Γb _ _ hdab iha ihb =>
    rcases multiset_add_eq_add (by simpa using congrArg rootInps hd_eq.symm :
      rootInps Da + rootInps Db = rootInps Δ₁ + rootInps Δ₂) with
      ⟨I₁₁, I₁₂, I₂₁, I₂₂, hIa, hIb, hI₁, hI₂⟩
    rcases multiset_add_eq_add (by simpa using congrArg rootNests hd_eq.symm :
      rootNests Da + rootNests Db = rootNests Δ₁ + rootNests Δ₂) with
      ⟨N₁₁, N₁₂, N₂₁, N₂₂, hNa, hNb, hN₁, hN₂⟩
    rcases iha (mkEq Da I₁₁ I₁₂ N₁₁ N₁₂ hIa hNa) with
      ⟨R₁₁, R₁₂, Γ₁₁, Γ₁₂, rfl, rfl, hda, h₁₁, h₁₂⟩
    rcases ihb (mkEq Db I₂₁ I₂₂ N₂₁ N₂₂ hIb hNb) with
      ⟨R₂₁, R₂₂, Γ₂₁, Γ₂₂, rfl, rfl, hdb, h₂₁, h₂₂⟩
    exact ⟨R₁₁ + R₂₁, R₁₂ + R₂₂, Γ₁₁ + Γ₂₁, Γ₁₂ + Γ₂₂, add_add_add_comm _ _ _ _,
      add_add_add_comm _ _ _ _,
      Set.disjoint_left.mpr fun q ⟨hql, hqu⟩ ⟨hqr, _⟩ => by
        rcases (labelsRel_add R₁₁ R₂₁ ▸ hql) with h₁ | h₂ <;>
          rcases (labelsRel_add R₁₂ R₂₂ ▸ hqr) with h₃ | h₄
        exacts [Set.disjoint_left.mp hda ⟨h₁, hqu⟩ ⟨h₃, hqu⟩,
          Set.disjoint_left.mp hdab ⟨by simp [h₁], hqu⟩ ⟨by simp [h₄], hqu⟩,
          Set.disjoint_left.mp hdab ⟨by simp [h₃], hqu⟩ ⟨by simp [h₂], hqu⟩,
          Set.disjoint_left.mp hdb ⟨h₂, hqu⟩ ⟨h₄, hqu⟩],
      mkEq Δ₁ I₁₁ I₂₁ N₁₁ N₂₁ hI₁ hN₁ ▸ .add h₁₁ h₂₁ (Set.disjoint_left.mpr fun q ⟨a, c⟩ ⟨b, _⟩ =>
        Set.disjoint_left.mp hdab ⟨by simp [a], c⟩ ⟨by simp [b], c⟩),
      mkEq Δ₂ I₁₂ I₂₂ N₁₂ N₂₂ hI₂ hN₂ ▸ .add h₁₂ h₂₂ (Set.disjoint_left.mpr fun q ⟨a, c⟩ ⟨b, _⟩ =>
        Set.disjoint_left.mp hdab ⟨by simp [a], c⟩ ⟨by simp [b], c⟩)⟩

/-- Fixed-root labeled tree derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ at root $r$. -/
inductive RCalcTreeDerivAt {L P α : Type*} (𝒜 : Set (AxiomSchema α)) (r : L) :
    ℕ → LabeledSequent L P α → Prop
  | id {R Γ w p} : IsLabeledTreeSeq r ⟨R, ⟨w, .atom p⟩ ::ₘ Γ, w, .atom p⟩ →
      RCalcTreeDerivAt 𝒜 r 0 ⟨R, ⟨w, .atom p⟩ ::ₘ Γ, w, .atom p⟩
  | botL {R Γ w u A} : IsLabeledTreeSeq r ⟨R, ⟨w, .bot⟩ ::ₘ Γ, u, A⟩ →
      RCalcTreeDerivAt 𝒜 r 0 ⟨R, ⟨w, .bot⟩ ::ₘ Γ, u, A⟩
  | serD {h R Γ w u v x A} : IsLabeledTreeSeq r ⟨R, Γ, v, A⟩ → AxiomSchema.ser x ∈ 𝒜 →
      u ∉ (LabeledSequent.mk R Γ v A).labels →
      RCalcTreeDerivAt 𝒜 r h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ → RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, Γ, v, A⟩
  | orL {h₁ h₂ R Γ w u A B C} : IsLabeledTreeSeq r ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r h₁ ⟨R, ⟨w, A⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r (max h₁ h₂ + 1) ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, u, C⟩
  | orR₁ {h R Γ w A₁} (A₂ : Formula P α) : IsLabeledTreeSeq r ⟨R, Γ, w, A₁.or A₂⟩ →
      RCalcTreeDerivAt 𝒜 r h ⟨R, Γ, w, A₁⟩ → RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | orR₂ {h R Γ w A₂} (A₁ : Formula P α) : IsLabeledTreeSeq r ⟨R, Γ, w, A₁.or A₂⟩ →
      RCalcTreeDerivAt 𝒜 r h ⟨R, Γ, w, A₂⟩ → RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | andL {h R Γ w u A B C} : IsLabeledTreeSeq r ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, u, C⟩
  | andR {h₁ h₂ R Γ w A B} : IsLabeledTreeSeq r ⟨R, Γ, w, A.and B⟩ →
      RCalcTreeDerivAt 𝒜 r h₁ ⟨R, Γ, w, A⟩ → RCalcTreeDerivAt 𝒜 r h₂ ⟨R, Γ, w, B⟩ →
      RCalcTreeDerivAt 𝒜 r (max h₁ h₂ + 1) ⟨R, Γ, w, A.and B⟩
  | impL {h₁ h₂ R Γ w u A B C} : IsLabeledTreeSeq r ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r h₁ ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, w, A⟩ →
      RCalcTreeDerivAt 𝒜 r h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      RCalcTreeDerivAt 𝒜 r (max h₁ h₂ + 1) ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, u, C⟩
  | impR {h R Γ w A B} : IsLabeledTreeSeq r ⟨R, Γ, w, A.imp B⟩ →
      RCalcTreeDerivAt 𝒜 r h ⟨R, ⟨w, A⟩ ::ₘ Γ, w, B⟩ →
      RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, Γ, w, A.imp B⟩
  | diaL {h R Γ w u v x A B} : IsLabeledTreeSeq r ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩ →
      u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels →
      RCalcTreeDerivAt 𝒜 r h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩
  | boxR {h R Γ w u x A} : IsLabeledTreeSeq r ⟨R, Γ, w, A.box x⟩ →
      u ∉ (LabeledSequent.mk R Γ w (A.box x)).labels →
      RCalcTreeDerivAt 𝒜 r h ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩ →
      RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, Γ, w, A.box x⟩
  | propDia {h R Γ w u x A} : IsLabeledTreeSeq r ⟨R, Γ, w, A.dia x⟩ → HasPropPath 𝒜 R x w u →
      RCalcTreeDerivAt 𝒜 r h ⟨R, Γ, u, A⟩ → RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, Γ, w, A.dia x⟩
  | propBox {h R Γ w u v x A B} : IsLabeledTreeSeq r ⟨R, ⟨w, A.box x⟩ ::ₘ Γ, v, B⟩ →
      HasPropPath 𝒜 R x w u → RCalcTreeDerivAt 𝒜 r h ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      RCalcTreeDerivAt 𝒜 r (h + 1) ⟨R, ⟨w, A.box x⟩ ::ₘ Γ, v, B⟩
/-- Every fixed-root tree derivation is a derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem RCalcTreeDerivAt.toDerivAt {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {r : L} {h : ℕ}
    {Λ : LabeledSequent L P α} (hd : RCalcTreeDerivAt 𝒜 r h Λ) : RCalcDerivAt 𝒜 h Λ := by
  induction hd with
  | id => exact .id _ _ _ _ | botL => exact .botL _ _ _ _ _
  | serD _ hs hf _ ih => exact .serD hs hf ih | orL _ _ _ ih₁ ih₂ => exact .orL ih₁ ih₂
  | orR₁ A₂ _ _ ih => exact .orR₁ A₂ ih | orR₂ A₁ _ _ ih => exact .orR₂ A₁ ih
  | andL _ _ ih => exact .andL ih | andR _ _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ _ ih₁ ih₂ => exact .impL ih₁ ih₂ | impR _ _ ih => exact .impR ih
  | diaL _ hf _ ih => exact .diaL hf ih | boxR _ hf _ ih => exact .boxR hf ih
  | propDia _ hp _ ih => exact .propDia hp ih | propBox _ hp _ ih => exact .propBox hp ih
/-- The conclusion of any `RCalcTreeDerivAt 𝒜 r` derivation is a labeled tree sequent at $r$. -/
theorem RCalcTreeDerivAt.isLabeledTreeSeq {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {r : L}
    {h : ℕ} {Λ : LabeledSequent L P α} (hd : RCalcTreeDerivAt 𝒜 r h Λ) : IsLabeledTreeSeq r Λ := by
  cases hd <;> assumption
/-- Disconnected `(d_x)` counterexample: applying `(d_x)` at labels $w, u$ disjoint from $r$ turns
$\emptyset, r : p \vdash r : p$ into a relational-forest premise that is not a labeled tree sequent
at any root. -/
theorem lemma11_disconnected_serD_counterexample {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} (hser : AxiomSchema.ser x ∈ 𝒜) {r w u : L} (hrw : r ≠ w) (hru : r ≠ u)
    (hwu : w ≠ u) (p : P) :
    IsLabeledTreeSeq r (⟨0, {⟨r, .atom p⟩}, r, .atom p⟩ : LabeledSequent L P α) ∧
    IsRelForest ({⟨w, x, u⟩} : Multiset (RelAtom L α)) ∧
    u ∉ (⟨0, {⟨r, .atom p⟩}, r, .atom p⟩ : LabeledSequent L P α).labels ∧
    RCalcDerivAt 𝒜 (0 + 1) ⟨0, {⟨r, .atom p⟩}, r, .atom p⟩ ∧
    RCalcDerivAt 𝒜 0 ⟨{⟨w, x, u⟩}, {⟨r, .atom p⟩}, r, .atom p⟩ ∧
    ¬ ∃ root, IsLabeledTreeSeq root
      (⟨{⟨w, x, u⟩}, {⟨r, .atom p⟩}, r, .atom p⟩ : LabeledSequent L P α) := by
  have hu : u ∉ (⟨0, {⟨r, .atom p⟩}, r, .atom p⟩ : LabeledSequent L P α).labels := by
    simp [hru.symm]
  have hd₀ : RCalcDerivAt 𝒜 0 ⟨{⟨w, x, u⟩}, {⟨r, .atom p⟩}, r, .atom p⟩ := by
    simpa using RCalcDerivAt.id {⟨w, x, u⟩} 0 r p
  refine ⟨⟨.empty, by simp⟩, .add_leaf_tgt .empty (by simp) hwu, hu,
    .serD hser hu (by simpa using hd₀), hd₀, fun ⟨root, hT, hsub⟩ => ?_⟩
  have hmem := hT.root_mem_of_ne_zero (Multiset.singleton_ne_zero _)
  have hnu := hT.root_not_tgt ⟨w, x, u⟩ (Multiset.mem_singleton_self _)
  rw [(by simpa using hmem : root = w ∨ root = u).resolve_right hnu.symm] at hsub
  rcases (by simpa [or_assoc] using hsub (Or.inr rfl) : r = w ∨ r = u) with rfl | rfl
  exacts [hrw rfl, hru rfl]

/-- Denumerable instantiation of `lemma11_disconnected_serD_counterexample` over `L = ℕ`, `P = ℕ`,
and `α = ℕ`. -/
theorem lemma11_disconnected_serD_counterexample_nat :
    let 𝒜 : Set (AxiomSchema ℕ) := {AxiomSchema.ser (.fwd 0)}
    IsLabeledTreeSeq (0 : ℕ) (⟨0, {⟨0, .atom 0⟩}, 0, .atom 0⟩ : LabeledSequent ℕ ℕ ℕ) ∧
    IsRelForest ({⟨1, .fwd 0, 2⟩} : Multiset (RelAtom ℕ ℕ)) ∧
    (2 : ℕ) ∉ (⟨0, {⟨0, .atom 0⟩}, 0, .atom 0⟩ : LabeledSequent ℕ ℕ ℕ).labels ∧
    RCalcDerivAt 𝒜 (0 + 1) ⟨0, {⟨0, .atom 0⟩}, 0, .atom 0⟩ ∧
    RCalcDerivAt 𝒜 0 ⟨{⟨1, .fwd 0, 2⟩}, {⟨0, .atom 0⟩}, 0, .atom 0⟩ ∧
    ¬ ∃ root, IsLabeledTreeSeq root
      (⟨{⟨1, .fwd 0, 2⟩}, {⟨0, .atom 0⟩}, 0, .atom 0⟩ : LabeledSequent ℕ ℕ ℕ) :=
  lemma11_disconnected_serD_counterexample (Set.mem_singleton _) (by decide) (by decide)
    (by decide) 0

private theorem propPath_tgt_and_restrict {L α : Type*} {R R_d : Multiset (RelAtom L α)}
    {S : Set L} {w u : L} (π : PropPath L α w u) (hin : π.InGraph (propGraph (R + R_d)))
    (hw : w ∈ S) (hR : labelsRel R ⊆ S) (hd : Disjoint S (labelsRel R_d)) :
    u ∈ S ∧ π.InGraph (propGraph R) := by
  induction π with
  | emp => exact ⟨hw, trivial⟩
  | @step _ v _ _ _ ih =>
    rcases hin with ⟨he, hrest⟩; rw [propGraph_add] at he
    rcases he with heR | heRd
    · have hv : v ∈ S := by
        rcases heR with ⟨a, ha, hdir | hdir⟩ <;> rcases Prod.mk.inj hdir with ⟨_, h2⟩
        exacts [hR ⟨a, ha, Or.inr (Prod.mk.inj h2).2⟩, hR ⟨a, ha, Or.inl (Prod.mk.inj h2).2⟩]
      exact let ⟨hu, hin'⟩ := ih hrest hv; ⟨hu, heR, hin'⟩
    · exfalso; rcases heRd with ⟨a, ha, hdir | hdir⟩
      exacts [Set.disjoint_left.mp hd hw ⟨a, ha, Or.inl (Prod.mk.inj hdir).1⟩,
        Set.disjoint_left.mp hd hw ⟨a, ha, Or.inr (Prod.mk.inj hdir).1⟩]
private theorem IsLabeledTreeSeq.of_sub {L P α : Type*} {r : L} {Λ Λ' : LabeledSequent L P α}
    (hT : IsLabeledTreeSeq r Λ) (hR : Λ'.rels = Λ.rels) (hL : Λ'.labels ⊆ Λ.labels) :
    IsLabeledTreeSeq r Λ' := ⟨hR ▸ hT.relTree, hL.trans (hR ▸ hT.labels_sub)⟩
private theorem IsLabeledTreeSeq.of_add_edge {L P α : Type*} {r w u : L} {x : ModalChar α}
    {Λ Λ' : LabeledSequent L P α} (hT : IsLabeledTreeSeq r Λ) (hw : w ∈ Λ.labels)
    (hu : u ∉ Λ.labels) (hR : Λ'.rels = ⟨w, x, u⟩ ::ₘ Λ.rels)
    (hL : Λ'.labels ⊆ insert u Λ.labels) : IsLabeledTreeSeq r Λ' := by
  refine ⟨hR ▸ .addLeaf hT.relTree (hT.labels_eq ▸ hw) (hT.labels_eq ▸ hu), hL.trans fun z hz => ?_⟩
  rw [hR]; rcases Set.mem_insert_iff.mp hz with rfl | hm
  · simp
  · rcases Set.mem_insert_iff.mp (hT.labels_sub hm) with rfl | hm' <;> simp [*]
private theorem disj_add_fresh {L P α : Type*} (w u : L) (x : ModalChar α)
    (R R_d : Multiset (RelAtom L α)) (Γ Γ' : Multiset (LabeledFormula L P α))
    (v v' : L) (A B : Formula P α)
    (hd : Disjoint (LabeledSequent.mk R Γ v A).labels (labelsRel R_d))
    (hfresh : u ∉ (LabeledSequent.mk (R + R_d) Γ v A).labels)
    (hsub : (LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R) Γ' v' B).labels ⊆
      insert u (LabeledSequent.mk R Γ v A).labels) :
    u ∉ (LabeledSequent.mk R Γ v A).labels ∧
      Disjoint (LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R) Γ' v' B).labels (labelsRel R_d) := by
  refine ⟨fun m => hfresh (by simp at m ⊢; tauto), Set.disjoint_left.mpr fun z hz hzRd => ?_⟩
  rcases Set.mem_insert_iff.mp (hsub hz) with rfl | hm
  exacts [hfresh (Or.inl (Or.inl (by simp [hzRd]))), Set.disjoint_left.mp hd hm hzRd]
private def PruneGoal {L P α : Type*} (𝒜 : Set (AxiomSchema α)) (r : L) (h : ℕ)
    (Λ' : LabeledSequent L P α) : Prop :=
  ∀ {R R_d : Multiset (RelAtom L α)}, Λ'.rels = R + R_d →
    IsLabeledTreeSeq r ⟨R, Λ'.ctx, Λ'.conclLabel, Λ'.conclForm⟩ →
    Disjoint (LabeledSequent.mk R Λ'.ctx Λ'.conclLabel Λ'.conclForm).labels (labelsRel R_d) →
    ∃ h' ≤ h, ((∀ x, AxiomSchema.ser x ∉ 𝒜) → h' = h) ∧
      RCalcTreeDerivAt 𝒜 r h' ⟨R, Λ'.ctx, Λ'.conclLabel, Λ'.conclForm⟩
private theorem prune_s1 {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {r : L} {h : ℕ}
    {RCs : Multiset (RelAtom L α)} {Γ₁ Γ₀ : Multiset (LabeledFormula L P α)} {q₁ q₀ : L}
    {C₁ C₀ : Formula P α} (ih : PruneGoal 𝒜 r h ⟨RCs, Γ₁, q₁, C₁⟩)
    (hs : ∀ R, (LabeledSequent.mk R Γ₁ q₁ C₁).labels ⊆ (LabeledSequent.mk R Γ₀ q₀ C₀).labels)
    (mk : ∀ {R n}, IsLabeledTreeSeq r ⟨R, Γ₀, q₀, C₀⟩ → RCalcTreeDerivAt 𝒜 r n ⟨R, Γ₁, q₁, C₁⟩ →
      RCalcTreeDerivAt 𝒜 r (n + 1) ⟨R, Γ₀, q₀, C₀⟩) : PruneGoal 𝒜 r (h + 1) ⟨RCs, Γ₀, q₀, C₀⟩ :=
  fun {R _} hR hT hd => by
    rcases ih hR (hT.of_sub rfl (hs R)) (hd.mono_left (hs R)) with ⟨n, l, e, d⟩
    exact ⟨n + 1, Nat.succ_le_succ l, fun hn => congrArg (· + 1) (e hn), mk hT d⟩
private theorem prune_s2 {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {r : L} {h₁ h₂ : ℕ}
    {RCs : Multiset (RelAtom L α)} {Γ₁ Γ₂ Γ₀ : Multiset (LabeledFormula L P α)} {q₁ q₂ q₀ : L}
    {C₁ C₂ C₀ : Formula P α} (ih₁ : PruneGoal 𝒜 r h₁ ⟨RCs, Γ₁, q₁, C₁⟩)
    (ih₂ : PruneGoal 𝒜 r h₂ ⟨RCs, Γ₂, q₂, C₂⟩)
    (hs₁ : ∀ R, (LabeledSequent.mk R Γ₁ q₁ C₁).labels ⊆ (LabeledSequent.mk R Γ₀ q₀ C₀).labels)
    (hs₂ : ∀ R, (LabeledSequent.mk R Γ₂ q₂ C₂).labels ⊆ (LabeledSequent.mk R Γ₀ q₀ C₀).labels)
    (mk : ∀ {R a b}, IsLabeledTreeSeq r ⟨R, Γ₀, q₀, C₀⟩ → RCalcTreeDerivAt 𝒜 r a ⟨R, Γ₁, q₁, C₁⟩ →
      RCalcTreeDerivAt 𝒜 r b ⟨R, Γ₂, q₂, C₂⟩ →
      RCalcTreeDerivAt 𝒜 r (max a b + 1) ⟨R, Γ₀, q₀, C₀⟩) :
    PruneGoal 𝒜 r (max h₁ h₂ + 1) ⟨RCs, Γ₀, q₀, C₀⟩ := fun {R _} hR hT hd => by
  rcases ih₁ hR (hT.of_sub rfl (hs₁ R)) (hd.mono_left (hs₁ R)) with ⟨a, la, ea, da⟩
  rcases ih₂ hR (hT.of_sub rfl (hs₂ R)) (hd.mono_left (hs₂ R)) with ⟨b, lb, eb, db⟩
  exact ⟨max a b + 1, Nat.succ_le_succ (max_le_max la lb),
    fun hn => by rw [ea hn, eb hn], mk hT da db⟩
private theorem prune_disconnected_to_tree {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {r : L}
    {h : ℕ} {Λ' : LabeledSequent L P α} (hd : RCalcDerivAt 𝒜 h Λ') : PruneGoal 𝒜 r h Λ' := by
  induction hd with
  | id => intro R _ _ hT _; exact ⟨0, le_rfl, fun _ => rfl, .id hT⟩
  | botL => intro R _ _ hT _; exact ⟨0, le_rfl, fun _ => rfl, .botL hT⟩
  | @serD _ _ Γ w u v x A hser hfresh _ ih =>
    intro R R_d hR hT hdisj; dsimp only at hR hT hdisj ⊢; subst hR
    by_cases hw : w ∈ (LabeledSequent.mk R Γ v A).labels
    · have hsub : (LabeledSequent.mk (⟨w, x, u⟩ ::ₘ R) Γ v A).labels ⊆
          insert u (LabeledSequent.mk R Γ v A).labels := fun q hq => by
        have hw' : w = v ∨ w ∈ labelsRel R ∨ w ∈ labelsCtx Γ := by simpa using hw
        have hq' : q = v ∨ ((q = w ∨ q = u) ∨ q ∈ labelsRel R) ∨ q ∈ labelsCtx Γ := by
          simpa using hq
        suffices q = u ∨ q = v ∨ q ∈ labelsRel R ∨ q ∈ labelsCtx Γ by simpa
        rcases hq' with rfl | ((rfl | rfl) | h) | h <;> tauto
      rcases disj_add_fresh w u x R R_d Γ Γ v v A A hdisj hfresh hsub with ⟨huR, hdisj'⟩
      rcases ih (R := ⟨w, x, u⟩ ::ₘ R) (Multiset.cons_add _ _ _).symm
        (hT.of_add_edge hw huR rfl hsub) hdisj' with ⟨h', hle, _, hd'⟩
      exact ⟨h' + 1, Nat.succ_le_succ hle, fun hno => absurd hser (hno _), .serD hT hser huR hd'⟩
    · have huR : u ∉ (LabeledSequent.mk R Γ v A).labels := fun m => hfresh (by simp at m ⊢; tauto)
      rcases ih (R := R) (R_d := ⟨w, x, u⟩ ::ₘ R_d) (by simp) hT
        (Set.disjoint_left.mpr fun z hz hzRd => by
          rcases (by simpa [or_assoc] using hzRd : z = w ∨ z = u ∨ z ∈ labelsRel R_d) with
            rfl | rfl | hm
          exacts [hw hz, huR hz, Set.disjoint_left.mp hdisj hz hm]) with ⟨h', hle, _, hd'⟩
      exact ⟨h', le_trans hle (Nat.le_succ _), fun hno => absurd hser (hno _), hd'⟩
  | orR₁ A₂ _ ih => exact prune_s1 ih (fun _ => by simp) fun hT => .orR₁ A₂ hT
  | orR₂ A₁ _ ih => exact prune_s1 ih (fun _ => by simp) fun hT => .orR₂ A₁ hT
  | andL _ ih => exact prune_s1 ih (fun _ q => by simp) fun hT => .andL hT
  | impR _ ih => exact prune_s1 ih (fun _ q => by simp) fun hT => .impR hT
  | andR _ _ ih₁ ih₂ =>
    exact prune_s2 ih₁ ih₂ (fun _ => by simp) (fun _ => by simp) fun hT => .andR hT
  | orL _ _ ih₁ ih₂ =>
    exact prune_s2 ih₁ ih₂ (fun _ q => by simp) (fun _ q => by simp) fun hT => .orL hT
  | impL _ _ ih₁ ih₂ =>
    exact prune_s2 ih₁ ih₂ (fun _ q => by simp; tauto) (fun _ q => by simp) fun hT => .impL hT
  | @diaL _ _ Γ w u v x A B hfresh _ ih =>
    intro R R_d hR hT hd; dsimp only at hR hT hd ⊢; subst hR
    rcases disj_add_fresh w u x R R_d (⟨w, A.dia x⟩ ::ₘ Γ) (⟨u, A⟩ ::ₘ Γ) v v B B hd hfresh
      (by intro q; simp; tauto) with ⟨huR, hd'⟩
    rcases ih (R := ⟨w, x, u⟩ ::ₘ R) (Multiset.cons_add _ _ _).symm
      (hT.of_add_edge (by simp) huR rfl (by intro q; simp; tauto)) hd' with ⟨h', hle, he, d⟩
    exact ⟨h' + 1, Nat.succ_le_succ hle, fun hn => congrArg (· + 1) (he hn), .diaL hT huR d⟩
  | @boxR _ _ Γ w u x A hfresh _ ih =>
    intro R R_d hR hT hd; dsimp only at hR hT hd ⊢; subst hR
    rcases disj_add_fresh w u x R R_d Γ Γ w u (A.box x) A hd hfresh (by intro q; simp; tauto)
      with ⟨huR, hd'⟩
    rcases ih (R := ⟨w, x, u⟩ ::ₘ R) (Multiset.cons_add _ _ _).symm
      (hT.of_add_edge (by simp) huR rfl (by intro q; simp; tauto)) hd' with ⟨h', hle, he, d⟩
    exact ⟨h' + 1, Nat.succ_le_succ hle, fun hn => congrArg (· + 1) (he hn), .boxR hT huR d⟩
  | @propDia _ _ Γ w₀ u₀ x₀ A₀ hpath _ ih =>
    intro R R_d hR hT hd; dsimp only at hR hT hd ⊢; subst hR; rcases hpath with ⟨p, hin, hstr⟩
    rcases propPath_tgt_and_restrict p hin (by simp) (fun _ h => by simp [h]) hd with ⟨hu, hinR⟩
    have hs : (LabeledSequent.mk R Γ u₀ A₀).labels ⊆
        (LabeledSequent.mk R Γ w₀ (A₀.dia x₀)).labels :=
      fun q hq => hq.elim Or.inl fun h => (by simpa using h : q = u₀) ▸ hu
    rcases ih rfl (hT.of_sub rfl hs) (hd.mono_left hs) with ⟨n, l, e, d⟩
    exact ⟨n + 1, Nat.succ_le_succ l, fun hn => congrArg (· + 1) (e hn),
      .propDia hT ⟨p, hinR, hstr⟩ d⟩
  | @propBox _ _ Γ w₀ u₀ v₀ x₀ A₀ B₀ hpath _ ih =>
    intro R R_d hR hT hd; dsimp only at hR hT hd ⊢; subst hR; rcases hpath with ⟨p, hin, hstr⟩
    rcases propPath_tgt_and_restrict p hin (by simp) (fun _ h => by simp [h]) hd with ⟨hu, hinR⟩
    have hs : (LabeledSequent.mk R (⟨w₀, A₀.box x₀⟩ ::ₘ ⟨u₀, A₀⟩ ::ₘ Γ) v₀ B₀).labels ⊆
        (LabeledSequent.mk R (⟨w₀, A₀.box x₀⟩ ::ₘ Γ) v₀ B₀).labels := fun q hq => by
      rcases hq with (h | h) | h; · exact Or.inl (Or.inl h)
      · rcases (by simpa [or_assoc] using h : q = u₀ ∨ q = w₀ ∨ q ∈ labelsCtx Γ) with
          rfl | rfl | hm
        exacts [hu, Or.inl (Or.inr (by simp)), Or.inl (Or.inr (by simp [hm]))]
      · exact Or.inr h
    rcases ih rfl (hT.of_sub rfl hs) (hd.mono_left hs) with ⟨n, l, e, d⟩
    exact ⟨n + 1, Nat.succ_le_succ l, fun hn => congrArg (· + 1) (e hn),
      .propBox hT ⟨p, hinR, hstr⟩ d⟩
/-- Every derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ of a labeled tree sequent rooted at $r$
transforms into a fixed-root labeled tree derivation at $r$ without increasing proof height. -/
theorem rcalcTreeDerivLe_of_derivAt {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {r : L} {h : ℕ}
    {Λ : LabeledSequent L P α} (hT : IsLabeledTreeSeq r Λ) (hd : RCalcDerivAt 𝒜 h Λ) :
    ∃ h' ≤ h, RCalcTreeDerivAt 𝒜 r h' Λ := by
  rcases Λ with ⟨R, Γ, q, C⟩
  rcases prune_disconnected_to_tree hd (R_d := 0) (by simp) hT (by simp) with ⟨h', hle, _, d⟩
  exact ⟨h', hle, d⟩
/-- When $\mathcal{A}$ contains no seriality axioms, every height-$h$ derivation in
$\mathbf{L}^*_\Sigma(\mathcal{A})$ of a labeled tree sequent at $r$ is unconditionally a fixed-root
labeled tree derivation at $r$ of height $h$. -/
theorem rcalcTreeDerivAt_of_no_ser {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hno : ∀ x, AxiomSchema.ser x ∉ 𝒜) {r : L} {h : ℕ} {Λ : LabeledSequent L P α}
    (hT : IsLabeledTreeSeq r Λ) (hd : RCalcDerivAt 𝒜 h Λ) : RCalcTreeDerivAt 𝒜 r h Λ := by
  rcases Λ with ⟨R, Γ, q, C⟩
  rcases prune_disconnected_to_tree hd (R_d := 0) (by simp) hT (by simp) with ⟨_, _, he, d⟩
  exact he hno ▸ d


end Papers.arxiv_2210_17139
end
