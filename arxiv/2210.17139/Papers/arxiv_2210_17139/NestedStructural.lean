module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.NestedEquivalence

/-!
# Height-Preserving Structural Rules in $\mathbf{L}^*_\Sigma(\mathcal{A})$ and Translation

Establishes height-preserving admissibility of $(\bot_r)$, weakening, relational contraction, and
formula contraction, plus height-preserving invertibility of $(\lor_l)$, $(\land_l)$,
$(\langle x \rangle_l)$, and $(\supset_l)$ (right premise) in the refined labeled calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$, and upgrades the translation from
$\mathbf{N}^*_\Sigma(\mathcal{A})$ to $\mathbf{L}^*_\Sigma(\mathcal{A})$ to be height-preserving
(`ncalcDerivAt_to_rcalcDerivLe`). Together with `rcalcDerivAt_to_ncalcDerivLe`, this provides the
structural engine for Figure 7 (`fig:structural-rules`) and Theorem 10 (`thm:nested-properties`)
in `NestedProperties.lean`, under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2210_17139.rcalc_botR_hp_admiss`,
  `Papers.arxiv_2210_17139.rcalc_wk_hp_admiss`,
  `Papers.arxiv_2210_17139.rcalc_ctrRel_hp_admiss`,
  `Papers.arxiv_2210_17139.rcalc_ctrForm_hp_admiss`: Height-preserving structural admissibility
  in $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.rcalc_orL_hp_invert`,
  `Papers.arxiv_2210_17139.rcalc_andL_hp_invert`,
  `Papers.arxiv_2210_17139.rcalc_diaL_hp_invert`,
  `Papers.arxiv_2210_17139.rcalc_impL_right_hp_invert`: Height-preserving invertibility in
  $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.ncalcDerivAt_to_rcalcDerivLe`: Height-preserving proof translation
  from $\mathbf{N}^*_\Sigma(\mathcal{A})$ to $\mathbf{L}^*_\Sigma(\mathcal{A})$.

## Source correspondence
* Height-preserving structural infrastructure for `thm:nested-properties` (`body-5.tex:337-385`)
  via `thm:nested-labeled-equiv` (`body-5.tex:266-272`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2210_17139

private abbrev Rels (L α : Type*) := Multiset (RelAtom L α)
private abbrev Ctx (L P α : Type*) := Multiset (LabeledFormula L P α)
private abbrev LSeq (L P α : Type*) := LabeledSequent L P α

@[simp] private theorem relAtom_map_eq {L L' α : Type*} (f : L → L') (s : L) (x : ModalChar α)
    (t : L) : RelAtom.mapLabel f ⟨s, x, t⟩ = ⟨f s, x, f t⟩ := rfl
@[simp] private theorem lf_map_eq {L L' P α : Type*} (f : L → L') (w : L) (A : Formula P α) :
    LabeledFormula.mapLabel f ⟨w, A⟩ = ⟨f w, A⟩ := rfl
@[simp] private theorem seq_map_eq {L L' P α : Type*} (f : L → L') (R : Rels L α)
    (Γ : Ctx L P α) (q : L) (C : Formula P α) :
    LabeledSequent.mapLabel f ⟨R, Γ, q, C⟩ =
      ⟨R.map (RelAtom.mapLabel f), Γ.map (LabeledFormula.mapLabel f), f q, C⟩ := rfl
@[simp] private theorem fillOut_eq {P α : Type*} (C : OutputCtx P α) (Δ : LHSSeq P α)
    (A : Formula P α) : C.fillOut Δ A = C.fillFull (.here Δ A) := rfl

private theorem subst_self {L : Type*} [DecidableEq L] (u v : L) : substLabel u v v = u :=
  ite_eq_left_iff.mpr fun h => absurd rfl h
private theorem subst_ne {L : Type*} [DecidableEq L] {u v z : L} (h : z ≠ v) :
    substLabel u v z = z := ite_eq_right_iff.mpr fun e => absurd e h
private theorem map_rels_subst_fresh {L α : Type*} [DecidableEq L] {u' u : L} {R : Rels L α}
    (hu : u ∉ labelsRel R) : R.map (RelAtom.mapLabel (substLabel u' u)) = R := by
  conv_rhs => rw [← Multiset.map_id R]
  refine Multiset.map_congr rfl fun r hr => ?_
  cases r with | mk s x t =>
    simp [subst_ne (fun e => hu ⟨⟨s, x, t⟩, hr, Or.inl e.symm⟩),
      subst_ne (fun e => hu ⟨⟨s, x, t⟩, hr, Or.inr e.symm⟩)]
private theorem map_ctx_subst_fresh {L P α : Type*} [DecidableEq L] {u' u : L} {Γ : Ctx L P α}
    (hu : u ∉ labelsCtx Γ) : Γ.map (LabeledFormula.mapLabel (substLabel u' u)) = Γ := by
  conv_rhs => rw [← Multiset.map_id Γ]
  refine Multiset.map_congr rfl fun lf hlf => ?_
  cases lf with | mk w A => simp [subst_ne (fun e => hu ⟨⟨w, A⟩, hlf, e.symm⟩)]
private theorem labels_eq_union {L P α : Type*} (R : Rels L α) (Γ : Ctx L P α) (v : L)
    (C : Formula P α) :
    (LabeledSequent.mk R Γ v C).labels = labelsRel R ∪ labelsCtx Γ ∪ {v} := rfl
private theorem fresh_not_rel {L P α : Type*} {R : Rels L α} {Γ : Ctx L P α} {v u : L}
    {C : Formula P α} (h : u ∉ (LabeledSequent.mk R Γ v C).labels) : u ∉ labelsRel R :=
  fun m => h (Or.inl (Or.inl m))
private theorem fresh_not_ctx {L P α : Type*} {R : Rels L α} {Γ : Ctx L P α} {v u : L}
    {C : Formula P α} (h : u ∉ (LabeledSequent.mk R Γ v C).labels) : u ∉ labelsCtx Γ :=
  fun m => h (Or.inl (Or.inr m))
private theorem fresh_ne_concl {L P α : Type*} {R : Rels L α} {Γ : Ctx L P α} {v u : L}
    {C : Formula P α} (h : u ∉ (LabeledSequent.mk R Γ v C).labels) : v ≠ u :=
  fun e => h (Or.inr e.symm)
private theorem mset_cons_overlap {β : Type*} {a b : β} {s t : Multiset β}
    (h : a ::ₘ s = b ::ₘ t) : (a = b ∧ s = t) ∨ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u := by
  classical
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · have hb : b ∈ s := (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self b t)).resolve_left
      (Ne.symm hab)
    refine Or.inr ⟨s.erase b, (Multiset.cons_erase hb).symm, (Multiset.cons_inj_right b).mp ?_⟩
    rw [← h, Multiset.cons_swap, Multiset.cons_erase hb]
private theorem mset_cons2_overlap {β : Type*} {a b : β} {s t : Multiset β}
    (h : a ::ₘ a ::ₘ s = b ::ₘ t) :
    (a = b ∧ t = a ::ₘ s) ∨ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ a ::ₘ u := by
  rcases mset_cons_overlap h with ⟨rfl, rfl⟩ | ⟨u₁, hu₁, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases mset_cons_overlap hu₁ with ⟨rfl, rfl⟩ | ⟨u₂, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨u₂, rfl, Multiset.cons_swap _ _ _⟩
private theorem cons3_rotate {β : Type*} (a b c : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]
private theorem cons4_rotate2 {β : Type*} (a b c d : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ d ::ₘ s = c ::ₘ d ::ₘ a ::ₘ b ::ₘ s := by
  rw [cons3_rotate a b c, cons3_rotate a b d]
private theorem propGraph_cons_dup {L α : Type*} (a : RelAtom L α) (R : Rels L α) :
    propGraph (a ::ₘ a ::ₘ R) = propGraph (a ::ₘ R) := by
  rw [propGraph_cons, propGraph_cons]; ext z <;> simp [or_assoc]
private theorem hasPropPath_ctrRel {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    {a : RelAtom L α} {R : Rels L α} {x : ModalChar α} {w u : L}
    (h : HasPropPath 𝒜 (a ::ₘ a ::ₘ R) x w u) : HasPropPath 𝒜 (a ::ₘ R) x w u :=
  HasPropPathInGraph.of_edges_eq (congrArg PropGraph.edges (propGraph_cons_dup a R)) h
private theorem fresh_of_ctrRel {L P α : Type*} {a : RelAtom L α} {R : Rels L α}
    {Γ : Ctx L P α} {v u : L} {C : Formula P α}
    (h : u ∉ (LabeledSequent.mk (a ::ₘ a ::ₘ R) Γ v C).labels) :
    u ∉ (LabeledSequent.mk (a ::ₘ R) Γ v C).labels := fun m => h <| by
  simp only [labels_eq_union, labelsRel_cons] at m ⊢
  rcases m with ((h1 | h2) | h3) | h4
  exacts [Or.inl (Or.inl (Or.inl h1)), Or.inl (Or.inl (Or.inr (Or.inr h2))),
    Or.inl (Or.inr h3), Or.inr h4]
private theorem fresh_of_ctrForm {L P α : Type*} {lf : LabeledFormula L P α} {R : Rels L α}
    {Γ : Ctx L P α} {v u : L} {C : Formula P α}
    (h : u ∉ (LabeledSequent.mk R (lf ::ₘ lf ::ₘ Γ) v C).labels) :
    u ∉ (LabeledSequent.mk R (lf ::ₘ Γ) v C).labels := fun m => h <| by
  simp only [labels_eq_union, labelsCtx_cons] at m ⊢
  rcases m with (h1 | (h2 | h3)) | h4
  exacts [Or.inl (Or.inl h1), Or.inl (Or.inr (Or.inl h2)),
    Or.inl (Or.inr (Or.inr (Or.inr h3))), Or.inr h4]

/-! ### Height-Preserving Structural Rules for $\mathbf{L}^*_\Sigma(\mathcal{A})$ -/

/-- Height-preserving admissibility of $(\bot_r)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_botR_hp_admiss {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {w : L}
    (A : Formula P α) (d : RCalcDerivAt 𝒜 h ⟨R, Γ, w, .bot⟩) :
    RCalcDerivLe 𝒜 h ⟨R, Γ, w, A⟩ := by
  generalize hΛ : (LabeledSequent.mk R Γ w .bot : LSeq L P α) = Λ at d
  induction d generalizing R Γ w with
  | id | orR₁ | orR₂ | andR | impR | boxR | propDia => cases hΛ
  | botL => cases hΛ; exact ⟨0, le_rfl, .botL _ _ _ _ A⟩
  | serD hser hfresh _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩
    exact ⟨h' + 1, by omega, .serD hser (by simpa [labels_eq_union] using hfresh) d'⟩
  | orL _ _ ih₁ ih₂ =>
    cases hΛ; rcases ih₁ rfl with ⟨h₁', hh₁', d₁'⟩; rcases ih₂ rfl with ⟨h₂', hh₂', d₂'⟩
    exact ⟨max h₁' h₂' + 1, by omega, .orL d₁' d₂'⟩
  | andL _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩; exact ⟨h' + 1, by omega, .andL d'⟩
  | impL d₁ _ _ ih₂ =>
    cases hΛ; rcases ih₂ rfl with ⟨h₂', hh₂', d₂'⟩
    exact ⟨max _ h₂' + 1, by omega, .impL d₁ d₂'⟩
  | diaL hfresh _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩
    exact ⟨h' + 1, by omega, .diaL (by simpa [labels_eq_union] using hfresh) d'⟩
  | propBox hpath _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩; exact ⟨h' + 1, by omega, .propBox hpath d'⟩

/-- Height-preserving weakening in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_wk_hp_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R R' : Multiset (RelAtom L α)} {Γ Γ' : Multiset (LabeledFormula L P α)} {w : L}
    {A : Formula P α} (d : RCalcDerivAt 𝒜 h ⟨R, Γ, w, A⟩) :
    RCalcDerivLe 𝒜 h ⟨R' + R, Γ' + Γ, w, A⟩ := by
  classical
  induction h using Nat.strongRecOn generalizing R R' Γ Γ' w A with
  | ind h ih =>
    cases d with
    | id => rw [Multiset.add_cons]; exact ⟨0, le_rfl, .id _ _ _ _⟩
    | botL => rw [Multiset.add_cons]; exact ⟨0, le_rfl, .botL _ _ _ _ _⟩
    | @serD h₀ _ _ w₀ u _ x _ hser hfresh d₀ =>
      let Λw : LSeq L P α := ⟨R' + R, Γ' + Γ, w, A⟩
      obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset Λw.labels_finite.toFinset
      have d₀' := rcalcDerivAt_mapLabel d₀ (substLabel u' u)
      simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, subst_self,
        map_rels_subst_fresh (fresh_not_rel hfresh),
        map_ctx_subst_fresh (fresh_not_ctx hfresh), subst_ne (fresh_ne_concl hfresh)] at d₀'
      rcases ih h₀ (Nat.lt_succ_self _) (R' := R') (Γ' := Γ') d₀' with ⟨h', hh', dw⟩
      rw [Multiset.add_cons] at dw
      exact ⟨h' + 1, by omega, .serD hser (by simpa [Λw] using hu') dw⟩
    | @orL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      rcases ih h₁ (by omega) (R' := R') (Γ' := Γ') d₁ with ⟨h₁', hh₁', d₁'⟩
      rcases ih h₂ (by omega) (R' := R') (Γ' := Γ') d₂ with ⟨h₂', hh₂', d₂'⟩
      rw [Multiset.add_cons] at d₁' d₂' ⊢
      exact ⟨max h₁' h₂' + 1, by omega, .orL d₁' d₂'⟩
    | @orR₁ h₀ _ _ _ _ A₂ d₀ =>
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀ with ⟨h', hh', d'⟩
      exact ⟨h' + 1, by omega, .orR₁ A₂ d'⟩
    | @orR₂ h₀ _ _ _ A₁ _ d₀ =>
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀ with ⟨h', hh', d'⟩
      exact ⟨h' + 1, by omega, .orR₂ A₁ d'⟩
    | @andL h₀ _ _ _ _ _ _ _ d₀ =>
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀ with ⟨h', hh', d'⟩
      rw [Multiset.add_cons, Multiset.add_cons] at d'; rw [Multiset.add_cons]
      exact ⟨h' + 1, by omega, .andL d'⟩
    | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
      rcases ih h₁ (by omega) (R' := R') (Γ' := Γ') d₁ with ⟨h₁', hh₁', d₁'⟩
      rcases ih h₂ (by omega) (R' := R') (Γ' := Γ') d₂ with ⟨h₂', hh₂', d₂'⟩
      exact ⟨max h₁' h₂' + 1, by omega, .andR d₁' d₂'⟩
    | @impL h₁ h₂ _ _ _ _ _ _ _ d₁ d₂ =>
      rcases ih h₁ (by omega) (R' := R') (Γ' := Γ') d₁ with ⟨h₁', hh₁', d₁'⟩
      rcases ih h₂ (by omega) (R' := R') (Γ' := Γ') d₂ with ⟨h₂', hh₂', d₂'⟩
      rw [Multiset.add_cons] at d₁' d₂' ⊢
      exact ⟨max h₁' h₂' + 1, by omega, .impL d₁' d₂'⟩
    | @impR h₀ _ _ _ _ _ d₀ =>
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀ with ⟨h', hh', d'⟩
      rw [Multiset.add_cons] at d'; exact ⟨h' + 1, by omega, .impR d'⟩
    | @diaL h₀ _ Γ₀ w₀ u _ x B _ hfresh d₀ =>
      let Λw : LSeq L P α := ⟨R' + R, ⟨w₀, B.dia x⟩ ::ₘ (Γ' + Γ₀), w, A⟩
      obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset Λw.labels_finite.toFinset
      have hw₀u : w₀ ≠ u := fun e => fresh_not_ctx hfresh
        ⟨⟨w₀, B.dia x⟩, Multiset.mem_cons_self _ _, e.symm⟩
      have huΓ₀ : u ∉ labelsCtx Γ₀ := fun ⟨lf, hlf, hl⟩ =>
        fresh_not_ctx hfresh ⟨lf, Multiset.mem_cons_of_mem hlf, hl⟩
      have d₀' := rcalcDerivAt_mapLabel d₀ (substLabel u' u)
      simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, lf_map_eq, subst_self,
        subst_ne hw₀u, map_rels_subst_fresh (fresh_not_rel hfresh),
        map_ctx_subst_fresh huΓ₀, subst_ne (fresh_ne_concl hfresh)] at d₀'
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀' with ⟨h', hh', dw⟩
      rw [Multiset.add_cons, Multiset.add_cons] at dw; rw [Multiset.add_cons]
      exact ⟨h' + 1, by omega, .diaL (by simpa [Λw] using hu') dw⟩
    | @boxR h₀ _ _ _ u x B hfresh d₀ =>
      let Λw : LSeq L P α := ⟨R' + R, Γ' + Γ, w, B.box x⟩
      obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset Λw.labels_finite.toFinset
      have d₀' := rcalcDerivAt_mapLabel d₀ (substLabel u' u)
      simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, subst_self,
        subst_ne (fresh_ne_concl hfresh), map_rels_subst_fresh (fresh_not_rel hfresh),
        map_ctx_subst_fresh (fresh_not_ctx hfresh)] at d₀'
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀' with ⟨h', hh', dw⟩
      rw [Multiset.add_cons] at dw
      exact ⟨h' + 1, by omega, .boxR (by simpa [Λw] using hu') dw⟩
    | @propDia h₀ _ _ _ _ _ _ hpath d₀ =>
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀ with ⟨h', hh', dw⟩
      exact ⟨h' + 1, by omega, .propDia (hasPropPath_of_sub (fun _ m =>
        Multiset.mem_add.mpr (Or.inr m)) hpath) dw⟩
    | @propBox h₀ _ _ _ _ _ _ _ _ hpath d₀ =>
      rcases ih h₀ (by omega) (R' := R') (Γ' := Γ') d₀ with ⟨h', hh', dw⟩
      rw [Multiset.add_cons, Multiset.add_cons] at dw; rw [Multiset.add_cons]
      exact ⟨h' + 1, by omega, .propBox (hasPropPath_of_sub (fun _ m =>
        Multiset.mem_add.mpr (Or.inr m)) hpath) dw⟩

/-- Height-preserving relational contraction in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_ctrRel_hp_admiss {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {a : RelAtom L α} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A : Formula P α} (d : RCalcDerivAt 𝒜 h ⟨a ::ₘ a ::ₘ R, Γ, w, A⟩) :
    RCalcDerivLe 𝒜 h ⟨a ::ₘ R, Γ, w, A⟩ := by
  generalize hΛ : (LabeledSequent.mk (a ::ₘ a ::ₘ R) Γ w A : LSeq L P α) = Λ at d
  induction d generalizing R Γ w A with
  | id => cases hΛ; exact ⟨0, le_rfl, .id _ _ _ _⟩
  | botL => cases hΛ; exact ⟨0, le_rfl, .botL _ _ _ _ _⟩
  | @serD _ _ _ w₀ u _ x _ hser hfresh _ ih =>
    cases hΛ
    rcases ih (R := ⟨w₀, x, u⟩ ::ₘ R)
      (congrArg (LabeledSequent.mk · _ _ _) (cons3_rotate a a _ R)) with ⟨h', hh', d'⟩
    rw [Multiset.cons_swap] at d'
    exact ⟨h' + 1, by omega, .serD hser (fresh_of_ctrRel hfresh) d'⟩
  | orL _ _ ih₁ ih₂ =>
    cases hΛ; rcases ih₁ rfl with ⟨h₁', hh₁', d₁'⟩; rcases ih₂ rfl with ⟨h₂', hh₂', d₂'⟩
    exact ⟨max h₁' h₂' + 1, by omega, .orL d₁' d₂'⟩
  | orR₁ A₂ _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩; exact ⟨h' + 1, by omega, .orR₁ A₂ d'⟩
  | orR₂ A₁ _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩; exact ⟨h' + 1, by omega, .orR₂ A₁ d'⟩
  | andL _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩; exact ⟨h' + 1, by omega, .andL d'⟩
  | andR _ _ ih₁ ih₂ =>
    cases hΛ; rcases ih₁ rfl with ⟨h₁', hh₁', d₁'⟩; rcases ih₂ rfl with ⟨h₂', hh₂', d₂'⟩
    exact ⟨max h₁' h₂' + 1, by omega, .andR d₁' d₂'⟩
  | impL _ _ ih₁ ih₂ =>
    cases hΛ; rcases ih₁ rfl with ⟨h₁', hh₁', d₁'⟩; rcases ih₂ rfl with ⟨h₂', hh₂', d₂'⟩
    exact ⟨max h₁' h₂' + 1, by omega, .impL d₁' d₂'⟩
  | impR _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩; exact ⟨h' + 1, by omega, .impR d'⟩
  | @diaL _ _ _ w₀ u _ x _ _ hfresh _ ih =>
    cases hΛ
    rcases ih (R := ⟨w₀, x, u⟩ ::ₘ R)
      (congrArg (LabeledSequent.mk · _ _ _) (cons3_rotate a a _ R)) with ⟨h', hh', d'⟩
    rw [Multiset.cons_swap] at d'
    exact ⟨h' + 1, by omega, .diaL (fresh_of_ctrRel hfresh) d'⟩
  | @boxR _ _ _ w₀ u x _ hfresh _ ih =>
    cases hΛ
    rcases ih (R := ⟨w₀, x, u⟩ ::ₘ R)
      (congrArg (LabeledSequent.mk · _ _ _) (cons3_rotate a a _ R)) with ⟨h', hh', d'⟩
    rw [Multiset.cons_swap] at d'
    exact ⟨h' + 1, by omega, .boxR (fresh_of_ctrRel hfresh) d'⟩
  | propDia hpath _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩
    exact ⟨h' + 1, by omega, .propDia (hasPropPath_ctrRel hpath) d'⟩
  | propBox hpath _ ih =>
    cases hΛ; rcases ih rfl with ⟨h', hh', d'⟩
    exact ⟨h' + 1, by omega, .propBox (hasPropPath_ctrRel hpath) d'⟩

private theorem rcalc_repForm_hp {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (w₀ : L) (F : Formula P α) (R_rep : Rels L α) (Δ_rep : Ctx L P α)
    (hF_atom : ∀ p, F ≠ .atom p) (hF_bot : F ≠ .bot) (hF_box : ∀ (B : Formula P α) y, F ≠ B.box y)
    (h_or : ∀ {h₁ h₂} {R : Rels L α} {Γ : Ctx L P α} {v C A B}, F = A.or B →
      RCalcDerivAt 𝒜 h₁ ⟨R, ⟨w₀, A⟩ ::ₘ Γ, v, C⟩ →
      RCalcDerivAt 𝒜 h₂ ⟨R, ⟨w₀, B⟩ ::ₘ Γ, v, C⟩ →
      RCalcDerivLe 𝒜 (max h₁ h₂ + 1) ⟨R_rep + R, Δ_rep + Γ, v, C⟩)
    (h_and : ∀ {h} {R : Rels L α} {Γ : Ctx L P α} {v C A B}, F = A.and B →
      RCalcDerivAt 𝒜 h ⟨R, ⟨w₀, A⟩ ::ₘ ⟨w₀, B⟩ ::ₘ Γ, v, C⟩ →
      RCalcDerivLe 𝒜 (h + 1) ⟨R_rep + R, Δ_rep + Γ, v, C⟩)
    (h_imp : ∀ {h₁ h₂} {R : Rels L α} {Γ : Ctx L P α} {v C A B}, F = A.imp B →
      RCalcDerivAt 𝒜 h₁ ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, w₀, A⟩ →
      RCalcDerivAt 𝒜 h₂ ⟨R, ⟨w₀, B⟩ ::ₘ Γ, v, C⟩ →
      RCalcDerivLe 𝒜 (max h₁ h₂ + 1) ⟨R_rep + R, Δ_rep + Γ, v, C⟩)
    (h_dia : ∀ {h} {R : Rels L α} {Γ : Ctx L P α} {u v x C A}, F = A.dia x →
      u ∉ (LabeledSequent.mk R (⟨w₀, A.dia x⟩ ::ₘ Γ) v C).labels →
      RCalcDerivAt 𝒜 h ⟨⟨w₀, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, C⟩ →
      RCalcDerivLe 𝒜 (h + 1) ⟨R_rep + R, Δ_rep + Γ, v, C⟩) :
    ∀ {h} {R : Rels L α} {Γ : Ctx L P α} {v C},
      RCalcDerivAt 𝒜 h ⟨R, ⟨w₀, F⟩ ::ₘ Γ, v, C⟩ →
      RCalcDerivLe 𝒜 h ⟨R_rep + R, Δ_rep + Γ, v, C⟩ := by
  classical
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro R Γ v C d
    have hstep : ∀ {Λ : LSeq L P α}, RCalcDerivAt 𝒜 h Λ →
        Λ = ⟨R, ⟨w₀, F⟩ ::ₘ Γ, v, C⟩ → RCalcDerivLe 𝒜 h ⟨R_rep + R, Δ_rep + Γ, v, C⟩ := by
      intro Λ d₀ hΛ
      cases d₀ with
      | @id R' Γ' w' p =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, _⟩ | ⟨Γ₀, rfl, rfl⟩
        · cases heq; exact absurd rfl (hF_atom p)
        · rw [Multiset.add_cons]; exact ⟨0, le_rfl, .id _ _ _ _⟩
      | @botL R' Γ' w' u' C' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, _⟩ | ⟨Γ₀, rfl, rfl⟩
        · cases heq; exact absurd rfl hF_bot
        · rw [Multiset.add_cons]; exact ⟨0, le_rfl, .botL _ _ _ _ _⟩
      | @serD h₀ R' Γ' w' u₀ v' y C' hser hfresh d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        let Λt : LSeq L P α := ⟨R_rep + R', Δ_rep + Γ, v', C'⟩
        obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset Λt.labels_finite.toFinset
        have d'' := rcalcDerivAt_mapLabel d' (substLabel u' u₀)
        simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, subst_self,
          map_rels_subst_fresh (fresh_not_rel hfresh),
          map_ctx_subst_fresh (fresh_not_ctx hfresh), subst_ne (fresh_ne_concl hfresh)] at d''
        rcases ih h₀ (by omega) d'' with ⟨h', hh', dr⟩
        rw [Multiset.add_cons] at dr
        exact ⟨h' + 1, by omega, .serD hser (by simpa [Λt] using hu') dr⟩
      | @orL h₁ h₂ R' Γ' w' u' A B C' d₁ d₂ =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rcases LabeledFormula.mk.inj heq with ⟨rfl, rfl⟩; exact h_or rfl d₁ d₂
        · rw [Multiset.cons_swap] at d₁ d₂
          rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', d₁'⟩
          rcases ih h₂ (by omega) d₂ with ⟨h₂', hh₂', d₂'⟩
          rw [Multiset.add_cons] at d₁' d₂' ⊢
          exact ⟨max h₁' h₂' + 1, by omega, .orL d₁' d₂'⟩
      | @orR₁ h₀ _ _ _ _ A₂ d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        exact ⟨h' + 1, by omega, .orR₁ A₂ dr⟩
      | @orR₂ h₀ _ _ _ A₁ _ d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        exact ⟨h' + 1, by omega, .orR₂ A₁ dr⟩
      | @andL h₀ R' Γ' w' u' A B C' d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rcases LabeledFormula.mk.inj heq with ⟨rfl, rfl⟩; exact h_and rfl d'
        · rw [cons3_rotate] at d'
          rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
          rw [Multiset.add_cons, Multiset.add_cons] at dr; rw [Multiset.add_cons]
          exact ⟨h' + 1, by omega, .andL dr⟩
      | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', d₁'⟩
        rcases ih h₂ (by omega) d₂ with ⟨h₂', hh₂', d₂'⟩
        exact ⟨max h₁' h₂' + 1, by omega, .andR d₁' d₂'⟩
      | @impL h₁ h₂ R' Γ' w' u' A B C' d₁ d₂ =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rcases LabeledFormula.mk.inj heq with ⟨rfl, rfl⟩; exact h_imp rfl d₁ d₂
        · rw [Multiset.cons_swap] at d₁ d₂
          rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', d₁'⟩
          rcases ih h₂ (by omega) d₂ with ⟨h₂', hh₂', d₂'⟩
          rw [Multiset.add_cons] at d₁' d₂' ⊢
          exact ⟨max h₁' h₂' + 1, by omega, .impL d₁' d₂'⟩
      | @impR h₀ _ _ _ _ _ d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rw [Multiset.cons_swap] at d'
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        rw [Multiset.add_cons] at dr; exact ⟨h' + 1, by omega, .impR dr⟩
      | @diaL h₀ R' Γ' w' u₀ v' x A C' hfresh d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rcases LabeledFormula.mk.inj heq with ⟨rfl, rfl⟩; exact h_dia rfl hfresh d'
        · let Λt : LSeq L P α := ⟨R_rep + R', ⟨w', A.dia x⟩ ::ₘ (Δ_rep + Γ₀), v', C'⟩
          obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset Λt.labels_finite.toFinset
          have hw'u : w' ≠ u₀ := fun e => fresh_not_ctx hfresh
            ⟨⟨w', A.dia x⟩, Multiset.mem_cons_self _ _, e.symm⟩
          have huΓ' : u₀ ∉ labelsCtx (⟨w₀, F⟩ ::ₘ Γ₀) := fun ⟨lf, hlf, hl⟩ =>
            fresh_not_ctx hfresh ⟨lf, Multiset.mem_cons_of_mem hlf, hl⟩
          have d'' := rcalcDerivAt_mapLabel d' (substLabel u' u₀)
          simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, lf_map_eq, subst_self,
            subst_ne hw'u, map_rels_subst_fresh (fresh_not_rel hfresh),
            map_ctx_subst_fresh huΓ', subst_ne (fresh_ne_concl hfresh)] at d''
          rw [Multiset.cons_swap] at d''
          rcases ih h₀ (by omega) d'' with ⟨h', hh', dr⟩
          rw [Multiset.add_cons, Multiset.add_cons] at dr; rw [Multiset.add_cons]
          exact ⟨h' + 1, by omega, .diaL (by simpa [Λt] using hu') dr⟩
      | @boxR h₀ R' Γ' w' u₀ x A hfresh d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        let Λt : LSeq L P α := ⟨R_rep + R', Δ_rep + Γ, w', A.box x⟩
        obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset Λt.labels_finite.toFinset
        have d'' := rcalcDerivAt_mapLabel d' (substLabel u' u₀)
        simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, subst_self,
          subst_ne (fresh_ne_concl hfresh), map_rels_subst_fresh (fresh_not_rel hfresh),
          map_ctx_subst_fresh (fresh_not_ctx hfresh)] at d''
        rcases ih h₀ (by omega) d'' with ⟨h', hh', dr⟩
        rw [Multiset.add_cons] at dr
        exact ⟨h' + 1, by omega, .boxR (by simpa [Λt] using hu') dr⟩
      | @propDia h₀ _ _ _ _ _ _ hpath d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        exact ⟨h' + 1, by omega, .propDia (hasPropPath_of_sub (fun _ m =>
          Multiset.mem_add.mpr (Or.inr m)) hpath) dr⟩
      | @propBox h₀ R' Γ' w' u' v' x A C' hpath d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons_overlap hΓ.symm with ⟨heq, _⟩ | ⟨Γ₀, rfl, rfl⟩
        · rcases LabeledFormula.mk.inj heq with ⟨_, rfl⟩; exact absurd rfl (hF_box A x)
        · rw [cons3_rotate] at d'
          rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
          rw [Multiset.add_cons, Multiset.add_cons] at dr; rw [Multiset.add_cons]
          exact ⟨h' + 1, by omega, .propBox (hasPropPath_of_sub (fun _ m =>
            Multiset.mem_add.mpr (Or.inr m)) hpath) dr⟩
    exact hstep d rfl

/-- Height-preserving invertibility of $(\lor_l)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_orL_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {w v : L}
    {A B C : Formula P α} (d : RCalcDerivAt 𝒜 h ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, v, C⟩) :
    RCalcDerivLe 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ Γ, v, C⟩ ∧ RCalcDerivLe 𝒜 h ⟨R, ⟨w, B⟩ ::ₘ Γ, v, C⟩ := by
  have h1 := rcalc_repForm_hp (𝒜 := 𝒜) w (A.or B) 0 {⟨w, A⟩}
    (fun _ h => by cases h) (by rintro ⟨⟩) (fun _ _ h => by cases h)
    (fun {h₁ _ _ _ _ _ _ _} heq d₁ _ => by cases heq; exact ⟨h₁, by omega, by simpa using d₁⟩)
    (fun heq _ => by cases heq) (fun heq _ _ => by cases heq) (fun heq _ _ => by cases heq) d
  have h2 := rcalc_repForm_hp (𝒜 := 𝒜) w (A.or B) 0 {⟨w, B⟩}
    (fun _ h => by cases h) (by rintro ⟨⟩) (fun _ _ h => by cases h)
    (fun {_ h₂ _ _ _ _ _ _} heq _ d₂ => by cases heq; exact ⟨h₂, by omega, by simpa using d₂⟩)
    (fun heq _ => by cases heq) (fun heq _ _ => by cases heq) (fun heq _ _ => by cases heq) d
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Height-preserving invertibility of $(\land_l)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_andL_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {w v : L}
    {A B C : Formula P α} (d : RCalcDerivAt 𝒜 h ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, v, C⟩) :
    RCalcDerivLe 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, v, C⟩ := by
  have h1 := rcalc_repForm_hp (𝒜 := 𝒜) w (A.and B) 0 (⟨w, A⟩ ::ₘ {⟨w, B⟩})
    (fun _ h => by cases h) (by rintro ⟨⟩) (fun _ _ h => by cases h)
    (fun heq _ _ => by cases heq)
    (fun {h₀ _ _ _ _ _ _} heq d₀ => by
      cases heq; exact ⟨h₀, by omega, by simpa [Multiset.cons_add] using d₀⟩)
    (fun heq _ _ => by cases heq) (fun heq _ _ => by cases heq) d
  simpa [Multiset.cons_add] using h1

/-- Height-preserving invertibility of $(\supset_l)$ (right premise) in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_impL_right_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {w v : L}
    {A B C : Formula P α} (d : RCalcDerivAt 𝒜 h ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, v, C⟩) :
    RCalcDerivLe 𝒜 h ⟨R, ⟨w, B⟩ ::ₘ Γ, v, C⟩ := by
  have h1 := rcalc_repForm_hp (𝒜 := 𝒜) w (A.imp B) 0 {⟨w, B⟩}
    (fun _ h => by cases h) (by rintro ⟨⟩) (fun _ _ h => by cases h)
    (fun heq _ _ => by cases heq) (fun heq _ => by cases heq)
    (fun {_ h₂ _ _ _ _ _ _} heq _ d₂ => by cases heq; exact ⟨h₂, by omega, by simpa using d₂⟩)
    (fun heq _ _ => by cases heq) d
  simpa using h1

/-- Height-preserving invertibility of $(\langle x \rangle_l)$ in
$\mathbf{L}^*_\Sigma(\mathcal{A})$ for any target label $u$. -/
theorem rcalc_diaL_hp_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {w u v : L}
    {x : ModalChar α} {A C : Formula P α}
    (d : RCalcDerivAt 𝒜 h ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, C⟩) :
    RCalcDerivLe 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, C⟩ := by
  classical
  have h1 := rcalc_repForm_hp (𝒜 := 𝒜) w (A.dia x) {⟨w, x, u⟩} {⟨u, A⟩}
    (fun _ h => by cases h) (by rintro ⟨⟩) (fun _ _ h => by cases h)
    (fun heq _ _ => by cases heq) (fun heq _ => by cases heq) (fun heq _ _ => by cases heq)
    (fun {h₀ R₀ Γ₀ u₀ v₀ y C₀ B} heq hfresh d₀ => by
      rcases Formula.dia.inj heq with ⟨rfl, rfl⟩
      have hwu : w ≠ u₀ := fun e => fresh_not_ctx hfresh
        ⟨⟨w, A.dia x⟩, Multiset.mem_cons_self _ _, e.symm⟩
      have huΓ : u₀ ∉ labelsCtx Γ₀ := fun ⟨lf, hlf, hl⟩ =>
        fresh_not_ctx hfresh ⟨lf, Multiset.mem_cons_of_mem hlf, hl⟩
      have d₀' := rcalcDerivAt_mapLabel d₀ (substLabel u u₀)
      simp only [seq_map_eq, Multiset.map_cons, relAtom_map_eq, lf_map_eq, subst_self,
        subst_ne hwu, map_rels_subst_fresh (fresh_not_rel hfresh),
        map_ctx_subst_fresh huΓ, subst_ne (fresh_ne_concl hfresh)] at d₀'
      exact ⟨h₀, by omega, by simpa using d₀'⟩) d
  simpa using h1

/-- Height-preserving formula contraction in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_ctrForm_hp_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {lf : LabeledFormula L P α} {v : L} {C : Formula P α}
    (d : RCalcDerivAt 𝒜 h ⟨R, lf ::ₘ lf ::ₘ Γ, v, C⟩) :
    RCalcDerivLe 𝒜 h ⟨R, lf ::ₘ Γ, v, C⟩ := by
  classical
  induction h using Nat.strongRecOn generalizing R Γ lf v C with
  | ind h ih =>
    have hstep : ∀ {Λ : LSeq L P α}, RCalcDerivAt 𝒜 h Λ →
        Λ = ⟨R, lf ::ₘ lf ::ₘ Γ, v, C⟩ → RCalcDerivLe 𝒜 h ⟨R, lf ::ₘ Γ, v, C⟩ := by
      intro Λ d₀ hΛ
      cases d₀ with
      | @id R' Γ' w' p =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, _⟩ | ⟨Γ₀, rfl, rfl⟩
        · exact ⟨0, le_rfl, .id _ _ _ _⟩
        · rw [Multiset.cons_swap]; exact ⟨0, le_rfl, .id _ _ _ _⟩
      | @botL R' Γ' w' u' C' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, _⟩ | ⟨Γ₀, rfl, rfl⟩
        · exact ⟨0, le_rfl, .botL _ _ _ _ _⟩
        · rw [Multiset.cons_swap]; exact ⟨0, le_rfl, .botL _ _ _ _ _⟩
      | @serD h₀ _ _ _ _ _ _ _ hser hfresh d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        exact ⟨h' + 1, by omega, .serD hser (fresh_of_ctrForm hfresh) dr⟩
      | @orL h₁ h₂ R' Γ' w' u' A B C' d₁ d₂ =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rw [Multiset.cons_swap] at d₁ d₂
          rcases (rcalc_orL_hp_invert d₁).1 with ⟨k₁, hk₁, d₁'⟩
          rcases (rcalc_orL_hp_invert d₂).2 with ⟨k₂, hk₂, d₂'⟩
          rcases ih k₁ (by omega) d₁' with ⟨h₁', hh₁', dc₁⟩
          rcases ih k₂ (by omega) d₂' with ⟨h₂', hh₂', dc₂⟩
          exact ⟨max h₁' h₂' + 1, by omega, .orL dc₁ dc₂⟩
        · rw [cons3_rotate, cons3_rotate] at d₁ d₂
          rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', d₁'⟩
          rcases ih h₂ (by omega) d₂ with ⟨h₂', hh₂', d₂'⟩
          rw [Multiset.cons_swap] at d₁' d₂' ⊢
          exact ⟨max h₁' h₂' + 1, by omega, .orL d₁' d₂'⟩
      | @orR₁ h₀ _ _ _ _ A₂ d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩; exact ⟨h' + 1, by omega, .orR₁ A₂ dr⟩
      | @orR₂ h₀ _ _ _ A₁ _ d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩; exact ⟨h' + 1, by omega, .orR₂ A₁ dr⟩
      | @andL h₀ R' Γ' w' u' A B C' d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rw [cons3_rotate] at d'
          rcases rcalc_andL_hp_invert d' with ⟨k, hk, d₁⟩
          rw [cons3_rotate] at d₁
          rcases ih k (by omega) d₁ with ⟨k₁, hk₁, d₂⟩
          rw [Multiset.cons_swap, cons3_rotate] at d₂
          rcases ih k₁ (by omega) d₂ with ⟨k₂, hk₂, d₃⟩
          rw [Multiset.cons_swap] at d₃
          exact ⟨k₂ + 1, by omega, .andL d₃⟩
        · rw [cons4_rotate2] at d'
          rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
          rw [← cons3_rotate] at dr; rw [Multiset.cons_swap]
          exact ⟨h' + 1, by omega, .andL dr⟩
      | @andR h₁ h₂ _ _ _ _ _ d₁ d₂ =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', d₁'⟩
        rcases ih h₂ (by omega) d₂ with ⟨h₂', hh₂', d₂'⟩
        exact ⟨max h₁' h₂' + 1, by omega, .andR d₁' d₂'⟩
      | @impL h₁ h₂ R' Γ' w' u' A B C' d₁ d₂ =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', dc₁⟩
          rw [Multiset.cons_swap] at d₂
          rcases rcalc_impL_right_hp_invert d₂ with ⟨k₂, hk₂, d₂'⟩
          rcases ih k₂ (by omega) d₂' with ⟨h₂', hh₂', dc₂⟩
          exact ⟨max h₁' h₂' + 1, by omega, .impL dc₁ dc₂⟩
        · rw [cons3_rotate, cons3_rotate] at d₁ d₂
          rcases ih h₁ (by omega) d₁ with ⟨h₁', hh₁', d₁'⟩
          rcases ih h₂ (by omega) d₂ with ⟨h₂', hh₂', d₂'⟩
          rw [Multiset.cons_swap] at d₁' d₂' ⊢
          exact ⟨max h₁' h₂' + 1, by omega, .impL d₁' d₂'⟩
      | @impR h₀ _ _ _ _ _ d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rw [cons3_rotate, cons3_rotate] at d'
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        rw [Multiset.cons_swap] at dr; exact ⟨h' + 1, by omega, .impR dr⟩
      | @diaL h₀ R' Γ' w' u v' x A C' hfresh d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rw [Multiset.cons_swap] at d'
          rcases rcalc_diaL_hp_invert (u := u) d' with ⟨k₁, hk₁, d₁⟩
          rcases rcalc_ctrRel_hp_admiss d₁ with ⟨k₂, hk₂, d₂⟩
          rcases ih k₂ (by omega) d₂ with ⟨k₃, hk₃, d₃⟩
          exact ⟨k₃ + 1, by omega, .diaL (fresh_of_ctrForm hfresh) d₃⟩
        · rw [cons3_rotate, cons3_rotate] at d'
          rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
          rw [Multiset.cons_swap] at dr; rw [Multiset.cons_swap]
          refine ⟨h' + 1, by omega, .diaL ?_ dr⟩
          have hfr' := fresh_of_ctrForm (by rwa [cons3_rotate, cons3_rotate] at hfresh)
          rwa [Multiset.cons_swap] at hfr'
      | @boxR h₀ _ _ _ _ _ _ hfresh d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        exact ⟨h' + 1, by omega, .boxR (fresh_of_ctrForm hfresh) dr⟩
      | @propDia h₀ _ _ _ _ _ _ hpath d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
        exact ⟨h' + 1, by omega, .propDia hpath dr⟩
      | @propBox h₀ R' Γ' w' u' v' x A C' hpath d' =>
        rcases LabeledSequent.mk.inj hΛ with ⟨rfl, hΓ, rfl, rfl⟩
        rcases mset_cons2_overlap hΓ.symm with ⟨rfl, rfl⟩ | ⟨Γ₀, rfl, rfl⟩
        · rw [cons3_rotate] at d'
          rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
          exact ⟨h' + 1, by omega, .propBox hpath dr⟩
        · rw [cons4_rotate2] at d'
          rcases ih h₀ (by omega) d' with ⟨h', hh', dr⟩
          rw [← cons3_rotate] at dr; rw [Multiset.cons_swap]
          exact ⟨h' + 1, by omega, .propBox hpath dr⟩
    exact hstep d rfl

private theorem rcalc_sub_ctx_hp {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Rels L α} {Γ₁ Γ₂ : Ctx L P α} {q : L} {C : Formula P α}
    (hsub : ∀ lf ∈ Γ₁, lf ∈ Γ₂) (hd : RCalcDerivAt 𝒜 h ⟨R, Γ₁, q, C⟩) :
    RCalcDerivLe 𝒜 h ⟨R, Γ₂, q, C⟩ := by
  classical
  rcases rcalc_wk_hp_admiss (R' := 0) (Γ' := Γ₂) hd with ⟨h₀, hh₀, dw⟩
  rw [zero_add] at dw
  suffices ∀ M : Ctx L P α, ∀ k, (∀ lf ∈ M, lf ∈ Γ₂) →
      RCalcDerivAt 𝒜 k ⟨R, Γ₂ + M, q, C⟩ → RCalcDerivLe 𝒜 k ⟨R, Γ₂, q, C⟩ by
    rcases this Γ₁ h₀ hsub dw with ⟨h', hh', d'⟩; exact ⟨h', hh'.trans hh₀, d'⟩
  intro M
  induction M using Multiset.induction_on with
  | empty => intro k _ d; exact ⟨k, le_rfl, by simpa using d⟩
  | cons a M' ih =>
    intro k hm d
    have ha : a ∈ Γ₂ := hm a (Multiset.mem_cons_self _ _)
    have d' : RCalcDerivAt 𝒜 k ⟨R, a ::ₘ a ::ₘ (Γ₂.erase a + M'), q, C⟩ := by
      rwa [← Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase ha]
    rcases rcalc_ctrForm_hp_admiss d' with ⟨k', hk', dc⟩
    have dc' : RCalcDerivAt 𝒜 k' ⟨R, Γ₂ + M', q, C⟩ := by
      simpa [← Multiset.cons_add, Multiset.cons_erase ha] using dc
    rcases ih k' (fun b hb => hm b (Multiset.mem_cons_of_mem hb)) dc' with ⟨k'', hk'', d''⟩
    exact ⟨k'', hk''.trans hk', d''⟩

/-! ### Height-Preserving Translation from $\mathbf{N}^*_\Sigma(\mathcal{A})$ to
$\mathbf{L}^*_\Sigma(\mathcal{A})$ -/

private theorem fresh_edge_disj {L α : Type*} {r w u : L} {x : ModalChar α} {R : Rels L α}
    (hu : u ∉ insert r (labelsRel R)) :
    Disjoint (labelsRel ({⟨w, x, u⟩} : Rels L α) \ {w}) (insert r (labelsRel R)) :=
  Set.disjoint_left.mpr fun z ⟨m, hzw⟩ hzr => by
    have hm : z = w ∨ z = u := by simpa [← Multiset.cons_zero, labelsRel_cons] using m
    exact hu (hm.resolve_left hzw ▸ hzr)

private theorem zero_rel_disj {L α : Type*} (w r : L) (R : Rels L α) :
    Disjoint (labelsRel (0 : Rels L α) \ {w}) (insert r (labelsRel R)) := by simp

private theorem ncalcDerivAt_to_rcalcLe_nat {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {S : FullSeq P α} (hd : NCalcDerivAt 𝒜 h S) :
    ∀ {r : ℕ} {Λ : LSeq ℕ P α}, RelatesNestedTree r S Λ → RCalcDerivLe 𝒜 h Λ := by
  classical
  have tr : ∀ {k r' r : ℕ} {S₀ : FullSeq P α} {Λ' Λ : LSeq ℕ P α},
      RelatesNestedTree r' S₀ Λ' → RelatesNestedTree r S₀ Λ → RCalcDerivLe 𝒜 k Λ' →
      RCalcDerivLe 𝒜 k Λ := fun h₁ h₂ ⟨k', hk', dk⟩ =>
    let ⟨f, _, hf⟩ := h₁.exists_mapLabel h₂; ⟨k', hk', hf ▸ rcalcDerivAt_mapLabel dk f⟩
  induction hd with
  | id C p =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hc := hf (.here (A := .atom p) (.inp w (.atom p))) (zero_rel_disj w 0 R)
    exact tr (by simpa using hc) hr ⟨0, le_rfl, .id _ _ _ _⟩
  | botIn C =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, _⟩
    have hc := hf (.inp w .bot) (zero_rel_disj w 0 R)
    exact tr (by simpa using hc) hr ⟨0, le_rfl, .botL _ _ _ _ _⟩
  | @andIn _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, _⟩
    have hp := hf (.add (.inp w A₁) (.inp w A₂) (by simp)) (zero_rel_disj w 0 R)
    have hc := hf (.inp w (A₁.and A₂)) (zero_rel_disj w 0 R)
    rcases ih (by simpa [Multiset.add_cons] using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa using hc) hr ⟨k + 1, by omega, .andL dk⟩
  | @orOut₁ _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hp := hf (.here (A := A₁) (.zero w)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.or A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa using hc) hr ⟨k + 1, by omega, .orR₁ A₂ dk⟩
  | @orOut₂ _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hp := hf (.here (A := A₂) (.zero w)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.or A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa using hc) hr ⟨k + 1, by omega, .orR₂ A₁ dk⟩
  | @orIn _ _ C A₁ A₂ _ _ ih₁ ih₂ =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, _⟩
    have p₁ := hf (.inp w A₁) (zero_rel_disj w 0 R); have p₂ := hf (.inp w A₂) (zero_rel_disj w 0 R)
    have hc := hf (.inp w (A₁.or A₂)) (zero_rel_disj w 0 R)
    rcases ih₁ (by simpa using p₁) with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ (by simpa using p₂) with ⟨k₂, hk₂, dk₂⟩
    exact tr (by simpa using hc) hr ⟨max k₁ k₂ + 1, by omega, .orL dk₁ dk₂⟩
  | @diaIn _ C x A _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, B, R, Γ, hT, hw, hf, _⟩
    let Λc : LSeq ℕ P α := ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, q, B⟩
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset Λc.labels_finite.toFinset
    have huL : u ∉ Λc.labels := by simpa [Λc] using hu
    have huR : u ∉ insert 0 (labelsRel R) := fun m => huL (by
      rcases (hT.labels_eq ▸ m : u ∈ (LabeledSequent.mk R Γ q B).labels) with (h | h) | h
      exacts [Or.inl (Or.inl h),
        Or.inl (Or.inr (let ⟨lf, hlf, hl⟩ := h; ⟨lf, Multiset.mem_cons_of_mem hlf, hl⟩)), Or.inr h])
    have hp := hf (RelatesLHSTree.nest (z := u) (x := x) (fun e => huR (e ▸ hw)) (by simp)
      (.inp u A)) (fresh_edge_disj huR)
    have hc := hf (.inp w (A.dia x)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa [Λc] using hc) hr ⟨k + 1, by omega, .diaL huL dk⟩
  | @impOut _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hp := hf (.here (A := A₂) (.inp w A₁)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.imp A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa using hc) hr ⟨k + 1, by omega, .impR dk⟩
  | @serD _ C x hser _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, B, R, Γ, hT, hw, hf, _⟩
    let Λc : LSeq ℕ P α := ⟨R, Γ, q, B⟩
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset Λc.labels_finite.toFinset
    have huL : u ∉ Λc.labels := by simpa [Λc] using hu
    have huR : u ∉ insert 0 (labelsRel R) := hT.labels_eq ▸ huL
    have hp := hf (RelatesLHSTree.nest (z := u) (x := x) (fun e => huR (e ▸ hw)) (by simp)
      (.zero u)) (fresh_edge_disj huR)
    have hc := hf (.zero w) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa [Λc] using hc) hr ⟨k + 1, by omega, .serD hser huL dk⟩
  | @impIn _ _ C A₁ A₂ _ _ ih₁ ih₂ =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, hp⟩
    have p₂ := hf (.inp w A₂) (zero_rel_disj w 0 R)
    have hc := hf (.inp w (A₁.imp A₂)) (zero_rel_disj w 0 R)
    rcases ih₁ (hp (A₁.imp A₂) A₁) with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ (by simpa using p₂) with ⟨k₂, hk₂, dk₂⟩
    exact tr (by simpa using hc) hr ⟨max k₁ k₂ + 1, by omega, .impL dk₁ dk₂⟩
  | @boxOut _ C x A _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, Γ, _, _, hw, hf⟩
    let Λc : LSeq ℕ P α := ⟨R, Γ, w, A.box x⟩
    obtain ⟨u, hu⟩ :=
      Infinite.exists_notMem_finset ((LabeledSequent.labels_finite Λc).insert 0).toFinset
    have huB : u ∉ insert 0 Λc.labels := by simpa [Λc] using hu
    have huR : u ∉ insert 0 (labelsRel R) := fun m => huB ((Set.mem_insert_iff.mp m).elim
      (· ▸ Set.mem_insert _ _) fun mR => Set.mem_insert_of_mem _ (Or.inl (Or.inl mR)))
    have hp := hf (RelatesNestedTree.step (x := x) (.zero w) (.here (A := A) (.zero u))
      (fun e => huR (e ▸ hw)) (by simp) (by simp)) (fresh_edge_disj huR)
    have hc := hf (.here (A := A.box x) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, hk, dk⟩
    exact tr (by simpa [Λc] using hc) hr
      ⟨k + 1, by omega, .boxR (fun m => huB (Set.mem_insert_of_mem _ m)) dk⟩
  | @andOut _ _ C A₁ A₂ _ _ ih₁ ih₂ =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have p₁ := hf (.here (A := A₁) (.zero w)) (zero_rel_disj w 0 R)
    have p₂ := hf (.here (A := A₂) (.zero w)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.and A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih₁ (by simpa using p₁) with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ (by simpa using p₂) with ⟨k₂, hk₂, dk₂⟩
    exact tr (by simpa using hc) hr ⟨max k₁ k₂ + 1, by omega, .andR dk₁ dk₂⟩
  | @propDia _ _ _ _ _ _ _ _ _ _ hp₁ hp₂ hpath _ ih =>
    intro r Λ hr; rcases hp₁.exists_relatesNestedTree with ⟨R₁, Γ₁, hr₁, _, e₁, f₁⟩
    rcases hp₂.exists_relatesNestedTree with ⟨R₂, Γ₂, hr₂, _, e₂, f₂⟩
    have hReq := hr₁.isLabeledTreeSeq.relTree.eq_of_propGraph_edges
      hr₂.isLabeledTreeSeq.relTree (e₁.symm.trans e₂)
    subst hReq
    rcases ih hr₂ with ⟨k₁, hk₁, dk₁⟩
    rcases rcalc_sub_ctx_hp (fun ⟨z, F⟩ m => (f₁ z F).mp ((f₂ z F).mpr m)) dk₁ with ⟨k₂, hk₂, dk₂⟩
    exact tr hr₁ hr ⟨k₂ + 1, by omega, .propDia (hpath.of_edges_eq e₁) dk₂⟩
  | @propBox _ _ w u _ _ _ x A hAdd hw hpath _ ih =>
    intro r Λ hr₀'; rcases hAdd.exists_relatesNestedTree with ⟨R, Γ, q, C_out, hr, hr', _, e, f⟩
    have hwΓ : ⟨w, A.box x⟩ ∈ Γ := (f w (A.box x)).mp hw
    rcases ih hr' with ⟨k, hk, dk⟩
    have dk' : RCalcDerivAt 𝒜 k ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ.erase ⟨w, A.box x⟩, q, C_out⟩ :=
      by rw [Multiset.cons_swap, Multiset.cons_erase hwΓ]; exact dk
    have dk'' := RCalcDerivAt.propBox (hpath.of_edges_eq e) dk'
    rw [Multiset.cons_erase hwΓ] at dk''
    exact tr hr hr₀' ⟨k + 1, by omega, dk''⟩

/-- Every derivation in $\mathbf{N}^*_\Sigma(\mathcal{A})$ transforms without height increase into
a derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ of any related labeled tree sequent. -/
theorem ncalcDerivAt_to_rcalcDerivLe {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {w : L} {h : ℕ} {S : FullSeq P α} {Λ : LabeledSequent L P α}
    (hd : NCalcDerivAt 𝒜 h S) (hrel : RelatesNestedTree w S Λ) :
    RCalcDerivLe 𝒜 h Λ := by
  have hrel₀ := relatesNestedTree_toLabeledTree (0 : ℕ) S
  rcases ncalcDerivAt_to_rcalcLe_nat hd hrel₀ with ⟨h', hh', d'⟩
  rcases hrel₀.exists_mapLabel hrel with ⟨f, _, hf⟩
  exact ⟨h', hh', hf ▸ rcalcDerivAt_mapLabel d' f⟩

end Papers.arxiv_2210_17139
end
