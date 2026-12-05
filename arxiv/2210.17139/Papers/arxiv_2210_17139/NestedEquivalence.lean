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

public import Papers.arxiv_2210_17139.NestedTranslation
public import Papers.arxiv_2210_17139.ForestCompleteness

/-!
# Proof Equivalence, Soundness, and Completeness of Nested Sequent Calculi

Formalizes bidirectional proof transformations between $\mathbf{L}^*_\Sigma(\mathcal{A})$ on
labeled tree sequents and $\mathbf{N}^*_\Sigma(\mathcal{A})$, plus soundness and completeness of
$\mathbf{N}^*_\Sigma(\mathcal{A})$, from Section 5 of Tim S. Lyon (`arXiv:2210.17139v1`), under
standard Lean axioms.

## Main declarations
* `Papers.arxiv_2210_17139.HasPropPathInGraph.of_edges_eq`,
  `Papers.arxiv_2210_17139.hasPropPath_mapLabel`,
  `Papers.arxiv_2210_17139.hasPropPath_of_sub`,
  `Papers.arxiv_2210_17139.rcalcDerivAt_mapLabel`: Graph-edge invariance, label renaming,
  and subset monotonicity for propagation paths and $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.PlaceOutAt.exists_relatesNestedTree`,
  `Papers.arxiv_2210_17139.AddInpAt.exists_relatesNestedTree`,
  `Papers.arxiv_2210_17139.OutputCtx.exists_relatesNestedTree`: Context and propagation-graph
  correspondences with labeled tree sequents.
* `Papers.arxiv_2210_17139.rcalcDerivAt_to_ncalcDerivLe`,
  `Papers.arxiv_2210_17139.ncalcDerivAt_to_rcalcDeriv`,
  `Papers.arxiv_2210_17139.rcalcDeriv_iff_ncalcDeriv_toNestedSeq`,
  `Papers.arxiv_2210_17139.ncalcDeriv_iff_rcalcDeriv_toLabeledTree`: Bidirectional proof
  equivalence between $\mathbf{N}^*_\Sigma(\mathcal{A})$ and $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.ncalcFormulaDeriv_iff_valid`,
  `Papers.arxiv_2210_17139.ncalcFormulaDeriv_iff_ikmThm`,
  `Papers.arxiv_2210_17139.ncalcDeriv_iff_sequentValid_toLabeledTree`: Soundness and
  completeness of $\mathbf{N}^*_\Sigma(\mathcal{A})$.

## Source correspondence
* Propagation-graph & context translations (`body-5.tex:40-238`) ->
  `RelatesNestedTree.exists_mapLabel`, `PlaceOutAt.exists_relatesNestedTree`,
  `AddInpAt.exists_relatesNestedTree`, `OutputCtx.exists_relatesNestedTree`,
  `InputCtx.exists_relatesNestedTree`
* `thm:nested-labeled-equiv` (`body-5.tex:266-272`) -> `rcalcDerivAt_to_ncalcDerivLe`,
  `ncalcDerivAt_to_rcalcDeriv`, `rcalcDeriv_iff_ncalcDeriv_toNestedSeq`,
  `ncalcDeriv_iff_rcalcDeriv_toLabeledTree`, `ncalcFormulaDeriv_iff_rcalcDeriv`
* `thm:nested-sound-complete` (`body-5.tex:275-282`) -> `ncalcFormulaDeriv_iff_valid`,
  `ncalcFormulaDeriv_iff_ikmThm`, `ncalcDeriv_iff_sequentValid_toLabeledTree`

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2210_17139

private abbrev Rels (L α : Type*) := Multiset (RelAtom L α)
private abbrev Ctx (L P α : Type*) := Multiset (LabeledFormula L P α)
private abbrev LSeq (L P α : Type*) := LabeledSequent L P α
private abbrev NPG (L P α : Type*) := NestedPropGraph L P α

private theorem ite_t {β : Type*} {p : Prop} [Decidable p] (hp : p) {a b : β} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h => absurd hp h
private theorem ite_f {β : Type*} {p : Prop} [Decidable p] (hp : ¬ p) {a b : β} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h => absurd h hp
@[simp] private theorem relAtom_map {L L' α : Type*} (f : L → L') (s : L) (x : ModalChar α)
    (t : L) : RelAtom.mapLabel f ⟨s, x, t⟩ = ⟨f s, x, f t⟩ := rfl
@[simp] private theorem lf_map {L L' P α : Type*} (f : L → L') (w : L) (A : Formula P α) :
    LabeledFormula.mapLabel f ⟨w, A⟩ = ⟨f w, A⟩ := rfl
@[simp] private theorem seq_map {L L' P α : Type*} (f : L → L') (R : Rels L α) (Γ : Ctx L P α)
    (q : L) (C : Formula P α) : LabeledSequent.mapLabel f ⟨R, Γ, q, C⟩ =
      ⟨R.map (RelAtom.mapLabel f), Γ.map (LabeledFormula.mapLabel f), f q, C⟩ := rfl
@[simp] private theorem fillOut_eq {P α : Type*} (C : OutputCtx P α) (Δ : LHSSeq P α)
    (A : Formula P α) : C.fillOut Δ A = C.fillFull (.here Δ A) := rfl
@[simp] private theorem fillFull_hole {P α : Type*} (Δ₀ : LHSSeq P α) (S : FullSeq P α) :
    (OutputCtx.hole Δ₀).fillFull S = match S with
      | .here Δ A => .here (Δ₀ + Δ) A | .step Δ x S' => .step (Δ₀ + Δ) x S' := by cases S <;> rfl
@[simp] private theorem fillFull_step {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : OutputCtx P α) (S : FullSeq P α) :
    (OutputCtx.step Δ₀ x C).fillFull S = .step Δ₀ x (C.fillFull S) := rfl
@[simp] private theorem lhsFill_hole {P α : Type*} (Δ₀ Δ : LHSSeq P α) :
    (LHSCtx.hole Δ₀).fill Δ = Δ₀ + Δ := rfl
@[simp] private theorem lhsFill_step {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : LHSCtx P α) (Δ : LHSSeq P α) :
    (LHSCtx.step Δ₀ x C).fill Δ = Δ₀ + .nest x (C.fill Δ) := rfl
@[simp] private theorem inpFill_deeper {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : InputCtx P α) (Δ : LHSSeq P α) :
    (InputCtx.deeper Δ₀ x C).fill Δ = .step Δ₀ x (C.fill Δ) := rfl
@[simp] private theorem inpPrune_deeper {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : InputCtx P α) : (InputCtx.deeper Δ₀ x C).prune = .step Δ₀ x C.prune := rfl

private def propPathMap {L₁ L₂ α : Type*} (f : L₁ → L₂) :
    ∀ {w u : L₁}, PropPath L₁ α w u → PropPath L₂ α (f w) (f u)
  | _, _, .emp w => .emp (f w) | _, _, .step x π => .step x (propPathMap f π)
private theorem propPathMap_toStr {L₁ L₂ α : Type*} (f : L₁ → L₂) {w u : L₁}
    (π : PropPath L₁ α w u) : (propPathMap f π).toStr = π.toStr := by
  induction π <;> simp [propPathMap, *]
private theorem hasPropPathInGraph_map {L₁ L₂ α : Type*} {𝒜 : Set (AxiomSchema α)}
    {G₁ : PropGraph L₁ α} {G₂ : PropGraph L₂ α} (f : L₁ → L₂)
    (he : ∀ a y b, (a, y, b) ∈ G₁.edges → (f a, y, f b) ∈ G₂.edges) {x : ModalChar α} {w u : L₁}
    (hp : HasPropPathInGraph 𝒜 G₁ x w u) : HasPropPathInGraph 𝒜 G₂ x (f w) (f u) := by
  rcases hp with ⟨π, hin, hstr⟩; refine ⟨propPathMap f π, ?_, by rwa [propPathMap_toStr]⟩
  clear hstr; induction π with
  | emp => exact trivial | step _ _ ih => exact ⟨he _ _ _ hin.1, ih hin.2⟩

/-- Propagation paths depend only on the directed labeled edge set of a `PropGraph`. -/
theorem HasPropPathInGraph.of_edges_eq {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    {G₁ G₂ : PropGraph L α} (he : G₁.edges = G₂.edges) {x : ModalChar α} {w u : L}
    (hp : HasPropPathInGraph 𝒜 G₁ x w u) : HasPropPathInGraph 𝒜 G₂ x w u :=
  hasPropPathInGraph_map id (fun _ _ _ m => he ▸ m) hp

private theorem mem_propGraph_edges_iff {L α : Type*} {R : Rels L α} {a b : L}
    {y : ModalChar α} : (a, y, b) ∈ (propGraph R).edges ↔
      ∃ r ∈ R, (a = r.src ∧ y = r.char ∧ b = r.tgt) ∨
        (a = r.tgt ∧ y = r.char.conv ∧ b = r.src) := by
  induction R using Multiset.induction_on with
  | empty => simp [propGraph_zero]
  | cons r R ih =>
    simp only [propGraph_cons, Multiset.mem_cons, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, ih]
    refine ⟨?_, ?_⟩
    · rintro ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨r', hr', h⟩)
      exacts [⟨r, Or.inl rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩,
        ⟨r, Or.inl rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩, ⟨r', Or.inr hr', h⟩]
    · rintro ⟨r', rfl | hr', ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      exacts [Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), Or.inl (Or.inr ⟨rfl, rfl, rfl⟩),
        Or.inr ⟨r', hr', Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inr ⟨r', hr', Or.inr ⟨rfl, rfl, rfl⟩⟩]

/-- Transport `HasPropPath` along an arbitrary label map $f : L_1 \to L_2$. -/
theorem hasPropPath_mapLabel {L₁ L₂ α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L₁ α)} (f : L₁ → L₂) {x : ModalChar α} {w u : L₁}
    (hp : HasPropPath 𝒜 R x w u) : HasPropPath 𝒜 (R.map (RelAtom.mapLabel f)) x (f w) (f u) :=
  hasPropPathInGraph_map f (fun _ _ _ hm => by
    rcases mem_propGraph_edges_iff.mp hm with ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact mem_propGraph_edges_iff.mpr
        ⟨r.mapLabel f, Multiset.mem_map_of_mem _ hr, Or.inl (by cases r; simp)⟩
    · exact mem_propGraph_edges_iff.mpr
        ⟨r.mapLabel f, Multiset.mem_map_of_mem _ hr, Or.inr (by cases r; simp)⟩) hp

/-- Transport `HasPropPath` along multiset inclusion $\mathcal{R}_1 \subseteq \mathcal{R}_2$. -/
theorem hasPropPath_of_sub {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R₁ R₂ : Multiset (RelAtom L α)} (hsub : ∀ r ∈ R₁, r ∈ R₂) {x : ModalChar α} {w u : L}
    (hp : HasPropPath 𝒜 R₁ x w u) : HasPropPath 𝒜 R₂ x w u :=
  hasPropPathInGraph_map id (fun _ _ _ hm =>
    let ⟨r, hr, h⟩ := mem_propGraph_edges_iff.mp hm
    mem_propGraph_edges_iff.mpr ⟨r, hsub r hr, h⟩) hp

private theorem map_rel_agree {L₁ L₂ α : Type*} {f g : L₁ → L₂} {R : Rels L₁ α}
    (hfg : ∀ z ∈ labelsRel R, f z = g z) :
    R.map (RelAtom.mapLabel f) = R.map (RelAtom.mapLabel g) :=
  Multiset.map_congr rfl fun a ha => by
    cases a; simp [hfg _ ⟨_, ha, Or.inl rfl⟩, hfg _ ⟨_, ha, Or.inr rfl⟩]
private theorem map_ctx_agree {L₁ L₂ P α : Type*} {f g : L₁ → L₂} {Γ : Ctx L₁ P α}
    (hfg : ∀ z ∈ labelsCtx Γ, f z = g z) :
    Γ.map (LabeledFormula.mapLabel f) = Γ.map (LabeledFormula.mapLabel g) :=
  Multiset.map_congr rfl fun lf hlf => by cases lf; simp [hfg _ ⟨_, hlf, rfl⟩]
private theorem fresh_map_step {L₁ L₂ P α : Type*} [Infinite L₂] (f : L₁ → L₂) (Λ₀ : LSeq L₁ P α)
    {u : L₁} (hf : u ∉ Λ₀.labels) :
    ∃ u' ∉ (Λ₀.mapLabel f).labels, ∃ f' : L₁ → L₂, f' u = u' ∧ (∀ z ∈ Λ₀.labels, f' z = f z) ∧
      Λ₀.rels.map (RelAtom.mapLabel f') = Λ₀.rels.map (RelAtom.mapLabel f) ∧
      Λ₀.ctx.map (LabeledFormula.mapLabel f') = Λ₀.ctx.map (LabeledFormula.mapLabel f) := by
  classical
  obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset (Λ₀.mapLabel f).labels_finite.toFinset
  refine ⟨u', by simpa using hu', fun z => if z = u then u' else f z, ite_t rfl,
    fun z m => ite_f (fun e : z = u => hf (e ▸ m)),
    map_rel_agree fun z m => ite_f (fun e : z = u => hf (Or.inl (Or.inl (e ▸ m)))),
    map_ctx_agree fun z m => ite_f (fun e : z = u => hf (Or.inl (Or.inr (e ▸ m))))⟩

/-- Height-preserving label renaming $f : L_1 \to L_2$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDerivAt_mapLabel {L₁ L₂ P α : Type*} [Infinite L₂] {𝒜 : Set (AxiomSchema α)}
    {h : ℕ} {Λ : LabeledSequent L₁ P α} (hd : RCalcDerivAt 𝒜 h Λ) (f : L₁ → L₂) :
    RCalcDerivAt 𝒜 h (Λ.mapLabel f) := by
  classical
  induction hd generalizing f with
  | id => simp only [seq_map, Multiset.map_cons, lf_map]; exact .id _ _ _ _
  | botL => simp only [seq_map, Multiset.map_cons, lf_map]; exact .botL _ _ _ _ _
  | orL _ _ i₁ i₂ => simp only [seq_map, Multiset.map_cons, lf_map] at *; exact .orL (i₁ f) (i₂ f)
  | orR₁ A₂ _ ih => simp only [seq_map] at *; exact .orR₁ A₂ (ih f)
  | orR₂ A₁ _ ih => simp only [seq_map] at *; exact .orR₂ A₁ (ih f)
  | andL _ ih => simp only [seq_map, Multiset.map_cons, lf_map] at *; exact .andL (ih f)
  | andR _ _ i₁ i₂ => simp only [seq_map] at *; exact .andR (i₁ f) (i₂ f)
  | impL _ _ i₁ i₂ => simp only [seq_map, Multiset.map_cons, lf_map] at *; exact .impL (i₁ f) (i₂ f)
  | impR _ ih => simp only [seq_map, Multiset.map_cons, lf_map] at *; exact .impR (ih f)
  | propDia hp _ ih => simp only [seq_map] at *; exact .propDia (hasPropPath_mapLabel f hp) (ih f)
  | propBox hp _ ih =>
    simp only [seq_map, Multiset.map_cons, lf_map] at *
    exact .propBox (hasPropPath_mapLabel f hp) (ih f)
  | @serD _ R Γ w _ v _ A hser hf _ ih =>
    rcases fresh_map_step f ⟨R, Γ, v, A⟩ hf with ⟨u', hu', f', hfu, hfl, hR, hΓ⟩; have d' := ih f'
    simp only [seq_map, Multiset.map_cons, relAtom_map] at d' ⊢
    rw [hR, hΓ, hfu, hfl v (Or.inr rfl)] at d'; exact .serD (w := f' w) hser hu' d'
  | @diaL _ R Γ w _ v x A B hf _ ih =>
    rcases fresh_map_step f ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩ hf with ⟨u', hu', f', hfu, hfl, hR, hΓ⟩
    have d' := ih f'; have hw := hfl w (Or.inl (Or.inr (by simp)))
    simp only [seq_map, Multiset.map_cons, relAtom_map, lf_map] at hΓ d' ⊢; rw [hw] at hΓ
    rw [hw, hR, (Multiset.cons_inj_right _).mp hΓ, hfu, hfl v (Or.inr rfl)] at d'
    exact .diaL (by simpa using hu') d'
  | @boxR _ R Γ w _ x A hf _ ih =>
    rcases fresh_map_step f ⟨R, Γ, w, A.box x⟩ hf with ⟨u', hu', f', hfu, hfl, hR, hΓ⟩
    have d' := ih f'; simp only [seq_map, Multiset.map_cons, relAtom_map] at d' ⊢
    rw [hR, hΓ, hfl w (Or.inr rfl), hfu] at d'; exact .boxR hu' d'

private theorem RelatesLHSTree.unique {L P α : Type*} {w : L} {Δ₁ Δ₂ : LHSSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} (h₁ : RelatesLHSTree w Δ₁ R Γ) (h₂ : RelatesLHSTree w Δ₂ R Γ) : Δ₁ = Δ₂ :=
  (FullSeq.here.inj (RelatesNestedTree.unique (RelatesNestedTree.here (A := .bot) h₁) (.here h₂))).1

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
    (by simp [rebuildLHS]) (fun _ => by simp [rebuildLHS, rootInps, rootNests])
    (fun _ _ _ => by simp [rebuildLHS, rootInps, rootNests]) fun _ _ i₁ i₂ => ?_
  simp only [rebuildLHS] at i₁ i₂ ⊢; simp only [map_add, Multiset.map_add, Multiset.sum_add]
  exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) i₁ i₂)
private theorem mset_eq_zero {β : Type*} {M N : Multiset β} (h : M + N = 0) : M = 0 ∧ N = 0 :=
  ⟨Multiset.eq_zero_of_subset_zero fun _ m => by simp [← h, m],
    Multiset.eq_zero_of_subset_zero fun _ m => by simp [← h, m]⟩
private theorem mset_eq_sng {β : Type*} {M N : Multiset β} {a : β} (h : M + N = {a}) :
    (M = {a} ∧ N = 0) ∨ (M = 0 ∧ N = {a}) := by
  induction M using Multiset.induction_on with
  | empty => exact Or.inr ⟨rfl, by simpa using h⟩
  | cons b M' _ =>
    rw [Multiset.cons_add] at h
    have hb : b = a := by simpa using (congrArg (b ∈ ·) h).mp (Multiset.mem_cons_self _ _)
    subst hb; rcases mset_eq_zero ((Multiset.cons_inj_right b).mp (by simpa using h)) with
      ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
private theorem mset_split {β : Type*} {M₁ M₂ N₁ N₂ : Multiset β} (h : M₁ + M₂ = N₁ + N₂) :
    ∃ A B C D, M₁ = A + B ∧ M₂ = C + D ∧ N₁ = A + C ∧ N₂ = B + D := by
  classical
  induction M₁ using Multiset.induction_on generalizing N₁ N₂ with
  | empty => exact ⟨0, 0, N₁, N₂, rfl, by simpa using h, (zero_add _).symm, (zero_add _).symm⟩
  | cons a M₁' ih =>
    rcases Multiset.mem_add.mp (h ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self a M₁')))
      with h₁ | h₂
    · rcases ih (N₁ := N₁.erase a) (N₂ := N₂) ((Multiset.cons_inj_right a).mp <| by
        rw [← Multiset.cons_add, h, ← Multiset.cons_erase h₁, Multiset.cons_add]; simp)
        with ⟨A, B, C, D, rfl, rfl, e, rfl⟩
      exact ⟨a ::ₘ A, B, C, D, by simp, rfl,
        by rw [← Multiset.cons_erase h₁, e, Multiset.cons_add], rfl⟩
    · rcases ih (N₁ := N₁) (N₂ := N₂.erase a) ((Multiset.cons_inj_right a).mp <| by
        rw [← Multiset.cons_add, h, ← Multiset.cons_erase h₂, Multiset.add_cons]; simp)
        with ⟨A, B, C, D, rfl, rfl, rfl, e⟩
      exact ⟨A, a ::ₘ B, C, D, by simp, rfl, rfl,
        by rw [← Multiset.cons_erase h₂, e, Multiset.cons_add]⟩
private theorem lhs_zero_inv {L P α : Type*} {v : L} {Δ : LHSSeq P α} {R : Rels L α} {Γ : Ctx L P α}
    (h : RelatesLHSTree v Δ R Γ) (hI : rootInps Δ = 0) (hN : rootNests Δ = 0) : R = 0 ∧ Γ = 0 := by
  induction h with
  | zero => exact ⟨rfl, rfl⟩ | inp => simp [rootInps] at hI | nest => simp [rootNests] at hN
  | add _ _ _ ih₁ ih₂ =>
    rcases mset_eq_zero (by simpa using hI) with ⟨i₁, i₂⟩
    rcases mset_eq_zero (by simpa using hN) with ⟨n₁, n₂⟩
    rcases ih₁ i₁ n₁ with ⟨rfl, rfl⟩; rcases ih₂ i₂ n₂ with ⟨rfl, rfl⟩; simp
private theorem lhs_inp_inv {L P α : Type*} {v : L} {Δ : LHSSeq P α} {A : Formula P α}
    {R : Rels L α} {Γ : Ctx L P α} (h : RelatesLHSTree v Δ R Γ) (hI : rootInps Δ = {A})
    (hN : rootNests Δ = 0) : R = 0 ∧ Γ = {⟨v, A⟩} := by
  induction h with
  | zero => simp [rootInps] at hI | nest => simp [rootNests] at hN
  | inp _ _ =>
    simp only [rootInps, LHSSeq.fold_inp, Multiset.singleton_inj] at hI; subst hI; exact ⟨rfl, rfl⟩
  | add h₁ h₂ _ ih₁ ih₂ =>
    rcases mset_eq_zero (by simpa using hN) with ⟨n₁, n₂⟩
    rcases mset_eq_sng (by simpa using hI) with ⟨i₁, i₂⟩ | ⟨i₁, i₂⟩
    · rcases lhs_zero_inv h₂ i₂ n₂ with ⟨rfl, rfl⟩; rcases ih₁ i₁ n₁ with ⟨rfl, rfl⟩; simp
    · rcases lhs_zero_inv h₁ i₁ n₁ with ⟨rfl, rfl⟩; rcases ih₂ i₂ n₂ with ⟨rfl, rfl⟩; simp
private theorem lhs_nest_inv {L P α : Type*} {v : L} {Δ Δ₀ : LHSSeq P α} {x : ModalChar α}
    {R : Rels L α} {Γ : Ctx L P α} (h : RelatesLHSTree v Δ R Γ) (hI : rootInps Δ = 0)
    (hN : rootNests Δ = {(x, Δ₀)}) :
    ∃ z R₁, z ≠ v ∧ v ∉ labelsRel R₁ ∧ R = ⟨v, x, z⟩ ::ₘ R₁ ∧ RelatesLHSTree z Δ₀ R₁ Γ := by
  induction h with
  | zero | inp => simp [rootNests] at hN
  | @nest _ z _ _ R₁ _ hzv hvR h₁ =>
    simp only [rootNests, LHSSeq.fold_nest, Multiset.singleton_inj, Prod.mk.injEq] at hN
    rcases hN with ⟨rfl, rfl⟩; exact ⟨z, R₁, hzv, hvR, rfl, h₁⟩
  | add h₁ h₂ _ ih₁ ih₂ =>
    rcases mset_eq_zero (by simpa using hI) with ⟨i₁, i₂⟩
    rcases mset_eq_sng (by simpa using hN) with ⟨n₁, n₂⟩ | ⟨n₁, n₂⟩
    · rcases lhs_zero_inv h₂ i₂ n₂ with ⟨rfl, rfl⟩; rcases ih₁ i₁ n₁ with ⟨z, R', hz, hv, rfl, h'⟩
      exact ⟨z, R', hz, hv, by simp, by simpa⟩
    · rcases lhs_zero_inv h₁ i₁ n₁ with ⟨rfl, rfl⟩; rcases ih₂ i₂ n₂ with ⟨z, R', hz, hv, rfl, h'⟩
      exact ⟨z, R', hz, hv, by simp, by simpa⟩
private theorem lhs_add_inv {L P α : Type*} {v : L} {Δ Δ₁ Δ₂ : LHSSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} (h : RelatesLHSTree v Δ R Γ) (hd_eq : Δ₁ + Δ₂ = Δ) :
    ∃ R₁ R₂ Γ₁ Γ₂, R = R₁ + R₂ ∧ Γ = Γ₁ + Γ₂ ∧ Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂ \ {v}) ∧
      RelatesLHSTree v Δ₁ R₁ Γ₁ ∧ RelatesLHSTree v Δ₂ R₂ Γ₂ := by
  have mkEq : ∀ (X : LHSSeq P α) A₁ A₂ B₁ B₂, rootInps X = A₁ + A₂ → rootNests X = B₁ + B₂ →
      rebuildLHS A₁ B₁ + rebuildLHS A₂ B₂ = X := fun X A₁ A₂ B₁ B₂ hA hB => by
    have hr := rebuildLHS_root X; rw [hA, hB] at hr
    simpa [rebuildLHS, Multiset.map_add, Multiset.sum_add, add_add_add_comm] using hr
  have eqZ : ∀ (X : LHSSeq P α), rootInps X = 0 → rootNests X = 0 → X = 0 := fun X hA hB => by
    rw [← rebuildLHS_root X, hA, hB]; simp [rebuildLHS]
  induction h generalizing Δ₁ Δ₂ with
  | zero u =>
    rcases mset_eq_zero (by simpa using congrArg rootInps hd_eq) with ⟨i₁, i₂⟩
    rcases mset_eq_zero (by simpa using congrArg rootNests hd_eq) with ⟨n₁, n₂⟩
    rw [eqZ Δ₁ i₁ n₁, eqZ Δ₂ i₂ n₂]; exact ⟨0, 0, 0, 0, by simp, by simp, by simp, .zero u, .zero u⟩
  | inp u A =>
    rcases mset_eq_zero (by simpa [rootNests] using congrArg rootNests hd_eq) with ⟨n₁, n₂⟩
    rcases mset_eq_sng (by simpa [rootInps] using congrArg rootInps hd_eq) with ⟨i₁, i₂⟩ | ⟨i₁, i₂⟩
    · have z₂ := eqZ Δ₂ i₂ n₂; subst z₂; simp only [add_zero] at hd_eq; subst hd_eq
      exact ⟨0, 0, {⟨u, A⟩}, 0, by simp, by simp, by simp, .inp u A, .zero u⟩
    · have z₁ := eqZ Δ₁ i₁ n₁; subst z₁; simp only [zero_add] at hd_eq; subst hd_eq
      exact ⟨0, 0, 0, {⟨u, A⟩}, by simp, by simp, by simp, .zero u, .inp u A⟩
  | @nest u z x _ R' Γ' hzu huR h' =>
    rcases mset_eq_zero (by simpa [rootInps] using congrArg rootInps hd_eq) with ⟨i₁, i₂⟩
    rcases mset_eq_sng (by simpa [rootNests] using congrArg rootNests hd_eq) with
      ⟨n₁, n₂⟩ | ⟨n₁, n₂⟩
    · have z₂ := eqZ Δ₂ i₂ n₂; subst z₂; simp only [add_zero] at hd_eq; subst hd_eq
      exact ⟨⟨u, x, z⟩ ::ₘ R', 0, Γ', 0, by simp, by simp, by simp, .nest hzu huR h', .zero u⟩
    · have z₁ := eqZ Δ₁ i₁ n₁; subst z₁; simp only [zero_add] at hd_eq; subst hd_eq
      exact ⟨0, ⟨u, x, z⟩ ::ₘ R', 0, Γ', by simp, by simp, by simp, .zero u, .nest hzu huR h'⟩
  | @add u Da Db _ _ _ _ _ _ hdab iha ihb =>
    rcases mset_split (by simpa using congrArg rootInps hd_eq.symm :
      rootInps Da + rootInps Db = rootInps Δ₁ + rootInps Δ₂) with
      ⟨I₁₁, I₁₂, I₂₁, I₂₂, hIa, hIb, hI₁, hI₂⟩
    rcases mset_split (by simpa using congrArg rootNests hd_eq.symm :
      rootNests Da + rootNests Db = rootNests Δ₁ + rootNests Δ₂) with
      ⟨N₁₁, N₁₂, N₂₁, N₂₂, hNa, hNb, hN₁, hN₂⟩
    rcases iha (mkEq Da I₁₁ I₁₂ N₁₁ N₁₂ hIa hNa) with ⟨R₁₁, R₁₂, Γ₁₁, Γ₁₂, rfl, rfl, hda, h₁₁, h₁₂⟩
    rcases ihb (mkEq Db I₂₁ I₂₂ N₂₁ N₂₂ hIb hNb) with ⟨R₂₁, R₂₂, Γ₂₁, Γ₂₂, rfl, rfl, hdb, h₂₁, h₂₂⟩
    exact ⟨R₁₁ + R₂₁, R₁₂ + R₂₂, Γ₁₁ + Γ₂₁, Γ₁₂ + Γ₂₂, add_add_add_comm _ _ _ _,
      add_add_add_comm _ _ _ _, Set.disjoint_left.mpr fun _ ⟨hql, hqu⟩ ⟨hqr, _⟩ => by
        rcases (labelsRel_add R₁₁ R₂₁ ▸ hql) with h₁ | h₂ <;>
          rcases (labelsRel_add R₁₂ R₂₂ ▸ hqr) with h₃ | h₄
        exacts [Set.disjoint_left.mp hda ⟨h₁, hqu⟩ ⟨h₃, hqu⟩,
          Set.disjoint_left.mp hdab ⟨by simp [h₁], hqu⟩ ⟨by simp [h₄], hqu⟩,
          Set.disjoint_left.mp hdab ⟨by simp [h₃], hqu⟩ ⟨by simp [h₂], hqu⟩,
          Set.disjoint_left.mp hdb ⟨h₂, hqu⟩ ⟨h₄, hqu⟩],
      mkEq Δ₁ I₁₁ I₂₁ N₁₁ N₂₁ hI₁ hN₁ ▸ .add h₁₁ h₂₁ (Set.disjoint_left.mpr fun _ ⟨a, c⟩ ⟨b, _⟩ =>
        Set.disjoint_left.mp hdab ⟨by simp [a], c⟩ ⟨by simp [b], c⟩),
      mkEq Δ₂ I₁₂ I₂₂ N₁₂ N₂₂ hI₂ hN₂ ▸ .add h₁₂ h₂₂ (Set.disjoint_left.mpr fun _ ⟨a, c⟩ ⟨b, _⟩ =>
        Set.disjoint_left.mp hdab ⟨by simp [a], c⟩ ⟨by simp [b], c⟩)⟩

private theorem exists_mapLabel_lhs {L₁ L₂ P α : Type*} {v₁ : L₁} {v₂ : L₂} {Δ : LHSSeq P α}
    {R₁ : Rels L₁ α} {Γ₁ : Ctx L₁ P α} {R₂ : Rels L₂ α} {Γ₂ : Ctx L₂ P α}
    (h₁ : RelatesLHSTree v₁ Δ R₁ Γ₁) (h₂ : RelatesLHSTree v₂ Δ R₂ Γ₂) :
    ∃ f : L₁ → L₂, f v₁ = v₂ ∧ R₁.map (RelAtom.mapLabel f) = R₂ ∧
      Γ₁.map (LabeledFormula.mapLabel f) = Γ₂ := by
  classical
  induction h₁ generalizing v₂ R₂ Γ₂ with
  | zero =>
    rcases lhs_zero_inv h₂ (map_zero _) (map_zero _) with ⟨rfl, rfl⟩
    exact ⟨fun _ => v₂, rfl, rfl, rfl⟩
  | inp _ A =>
    rcases lhs_inp_inv (A := A) h₂ (by simp [rootInps]) (by simp [rootNests]) with ⟨rfl, rfl⟩
    exact ⟨fun _ => v₂, rfl, rfl, rfl⟩
  | @nest v₁ z₁ x Δ' R₁' _ hzv₁ hv₁R₁ h₁' ih =>
    rcases lhs_nest_inv (x := x) (Δ₀ := Δ') h₂ (by simp [rootInps]) (by simp [rootNests]) with
      ⟨z₂, R₂', _, _, rfl, h₂'⟩
    rcases ih h₂' with ⟨f₀, hfz, hR, hΓ⟩
    let f : L₁ → L₂ := fun w => if w = v₁ then v₂ else f₀ w
    refine ⟨f, ite_t rfl, ?_, ?_⟩
    · simp only [Multiset.map_cons, relAtom_map, show f v₁ = v₂ from ite_t rfl,
        show f z₁ = z₂ from (ite_f hzv₁).trans hfz]
      rw [map_rel_agree (f := f) (g := f₀) (fun w hw => ite_f (fun e : w = v₁ => hv₁R₁ (e ▸ hw))),
        hR]
    · rw [map_ctx_agree (f := f) (g := f₀) fun w hw => ite_f fun e : w = v₁ =>
        (Set.mem_insert_iff.mp (h₁'.relTree_and_labels.2 (e ▸ hw))).elim hzv₁.symm hv₁R₁, hΓ]
  | @add v₁ _ _ R₁a R₁b _ _ h₁a h₁b hd₁ iha ihb =>
    rcases lhs_add_inv h₂ rfl with ⟨R₂a, R₂b, Γ₂a, Γ₂b, rfl, rfl, _, h₂a, h₂b⟩
    rcases iha h₂a with ⟨fa, hfa, hRa, hΓa⟩; rcases ihb h₂b with ⟨fb, hfb, hRb, hΓb⟩
    let f : L₁ → L₂ := fun w => if w ∈ labelsRel R₁a \ {v₁} then fa w else fb w
    have agA : ∀ w ∈ insert v₁ (labelsRel R₁a), f w = fa w := fun w hw =>
      (Classical.em (w = v₁)).elim (fun e => by simp [f, e, hfb, hfa]) fun hne =>
        ite_t ⟨(Set.mem_insert_iff.mp hw).resolve_left hne, hne⟩
    have agB : ∀ w ∈ insert v₁ (labelsRel R₁b), f w = fb w := fun w hw =>
      (Classical.em (w = v₁)).elim (fun e => by simp [f, e]) fun hne => ite_f fun m =>
        Set.disjoint_left.mp hd₁ m ⟨(Set.mem_insert_iff.mp hw).resolve_left hne, hne⟩
    refine ⟨f, (agB v₁ (Set.mem_insert _ _)).trans hfb, ?_, ?_⟩
    · simp only [Multiset.map_add]
      rw [map_rel_agree (fun w m => agA w (Set.mem_insert_of_mem _ m)),
        map_rel_agree (fun w m => agB w (Set.mem_insert_of_mem _ m)), hRa, hRb]
    · simp only [Multiset.map_add]
      rw [map_ctx_agree (fun w m => agA w (h₁a.relTree_and_labels.2 m)),
        map_ctx_agree (fun w m => agB w (h₁b.relTree_and_labels.2 m)), hΓa, hΓb]

/-- Any two labeled tree sequents related to the same full nested sequent $\Sigma$ are connected by
a root-preserving label renaming. -/
theorem RelatesNestedTree.exists_mapLabel {L₁ L₂ P α : Type*} {r₁ : L₁} {r₂ : L₂}
    {S : FullSeq P α} {Λ₁ : LabeledSequent L₁ P α} {Λ₂ : LabeledSequent L₂ P α}
    (h₁ : RelatesNestedTree r₁ S Λ₁) (h₂ : RelatesNestedTree r₂ S Λ₂) :
    ∃ f : L₁ → L₂, f r₁ = r₂ ∧ Λ₁.mapLabel f = Λ₂ := by
  classical
  induction h₁ generalizing r₂ Λ₂ with
  | here hL₁ =>
    cases h₂ with | here hL₂ =>
      rcases exists_mapLabel_lhs hL₁ hL₂ with ⟨f, hf, hR, hΓ⟩; exact ⟨f, hf, by simp [hf, hR, hΓ]⟩
  | @step r₁ z₁ q₁ _ _ _ R₁a R₁b _ _ _ hL₁ hN₁ hzv₁ hv₁R₁ hd₁ ih =>
    cases h₂ with | @step _ z₂ q₂ _ _ _ R₂a R₂b _ _ _ hL₂ hN₂ _ _ _ =>
      rcases exists_mapLabel_lhs hL₁ hL₂ with ⟨fa, hfa, hRa, hΓa⟩
      rcases ih hN₂ with ⟨fb, hfb, hΛb⟩; simp only [seq_map] at hΛb
      rcases LabeledSequent.mk.inj hΛb with ⟨hRb, hΓb, hqb, rfl⟩
      let U := insert z₁ (labelsRel R₁b)
      let f : L₁ → L₂ := fun w => if w ∈ U then fb w else if w = r₁ then r₂ else fa w
      have hrU : r₁ ∉ U := fun m => (Set.mem_insert_iff.mp m).elim hzv₁.symm hv₁R₁
      have agA : ∀ w ∈ insert r₁ (labelsRel R₁a), f w = fa w := fun w hw =>
        (Classical.em (w = r₁)).elim (fun e => by simp [f, e, hrU, hfa]) fun hne =>
          (ite_f (Set.disjoint_left.mp hd₁
            ⟨(Set.mem_insert_iff.mp hw).resolve_left hne, hne⟩)).trans (ite_f hne)
      have agB : ∀ w ∈ U, f w = fb w := fun _ hw => ite_t hw
      have hT₁ := hN₁.isLabeledTreeSeq
      refine ⟨f, by simp [f, hrU], ?_⟩
      simp only [seq_map, Multiset.map_cons, Multiset.map_add, relAtom_map,
        show f r₁ = r₂ by simp [f, hrU],
        show f z₁ = z₂ from (agB z₁ (Set.mem_insert _ _)).trans hfb,
        show f q₁ = q₂ from (agB q₁ (hT₁.labels_sub (Or.inr rfl))).trans hqb]
      rw [map_rel_agree (fun w m => agA w (Set.mem_insert_of_mem _ m)),
        map_rel_agree (fun w m => agB w (Set.mem_insert_of_mem _ m)),
        map_ctx_agree (fun w m => agA w (hL₁.relTree_and_labels.2 m)),
        map_ctx_agree (fun w m => agB w (hT₁.labels_sub (Or.inl (Or.inr m)))), hRa, hRb, hΓa, hΓb]

private theorem RelatesNestedTree.toPrune {L P α : Type*} {v : L} {S : FullSeq P α} {Λ : LSeq L P α}
    (h : RelatesNestedTree v S Λ) : RelatesLHSTree v S.prune Λ.rels Λ.ctx := by
  induction h with
  | here hL => exact hL
  | @step u z _ _ _ _ _ R₂ _ _ _ hL₁ _ hzu huR₂ hd ih =>
    simpa [Multiset.add_cons] using RelatesLHSTree.add hL₁ (.nest hzu huR₂ ih)
      (Set.disjoint_left.mpr fun w hw₁ ⟨hwc, hwu⟩ => Set.disjoint_left.mp hd hw₁ <|
        (by simpa [or_assoc] using hwc : w = u ∨ w = z ∨ w ∈ labelsRel R₂).elim
          (False.elim ∘ hwu) fun m => m.elim (· ▸ Set.mem_insert _ _) (Set.mem_insert_of_mem _))
private theorem RelatesNestedTree.addLHSLeft {L P α : Type*} {v : L} {Δ₀ : LHSSeq P α}
    {S : FullSeq P α} {R₀ : Rels L α} {Γ₀ : Ctx L P α} {Λ : LSeq L P α}
    (h₀ : RelatesLHSTree v Δ₀ R₀ Γ₀) (hS : RelatesNestedTree v S Λ)
    (hd : Disjoint (labelsRel R₀ \ {v}) (labelsRel Λ.rels \ {v})) :
    RelatesNestedTree v ((OutputCtx.hole Δ₀).fillFull S) ⟨R₀ + Λ.rels, Γ₀ + Λ.ctx,
      Λ.conclLabel, Λ.conclForm⟩ := by
  cases hS with
  | here hL => exact .here (.add h₀ hL hd)
  | @step _ z _ _ _ _ R₁ R₂ _ _ _ hL₁ hN₂ hzv hvR₂ hd₁₂ =>
    have hd₀₁ : Disjoint (labelsRel R₀ \ {v}) (labelsRel R₁ \ {v}) :=
      Set.disjoint_left.mpr fun _ hq₀ hq₁ => Set.disjoint_left.mp hd hq₀ ⟨by simp [hq₁.1], hq₁.2⟩
    have hd' : Disjoint (labelsRel (R₀ + R₁) \ {v}) (insert z (labelsRel R₂)) :=
      Set.disjoint_left.mpr fun _ ⟨hq₀₁, hqv⟩ hqz => (labelsRel_add R₀ R₁ ▸ hq₀₁).elim
        (fun hq₀ => Set.disjoint_left.mp hd ⟨hq₀, hqv⟩
          ⟨by rcases Set.mem_insert_iff.mp hqz with rfl | h <;> simp [*], hqv⟩)
        fun hq₁ => Set.disjoint_left.mp hd₁₂ ⟨hq₁, hqv⟩ hqz
    simpa [Multiset.add_cons, add_assoc] using
      RelatesNestedTree.step (.add h₀ hL₁ hd₀₁) hN₂ hzv hvR₂ hd'

private def canonFA {L P α : Type*} (Γ : Ctx L P α) : Set (L × PolarizedFormula P α) :=
  {p | ∃ z F, ⟨z, F⟩ ∈ Γ ∧ p = (z, .inp F)}
private def MatchesLHS {L P α : Type*} (r : L) (R : Rels L α) (Γ : Ctx L P α) (G : NPG L P α) :
    Prop := labelsRel R ⊆ G.verts ∧ G.verts ⊆ insert r (labelsRel R) ∧
      G.edges = (propGraph R).edges ∧ ∀ z F, (z, .inp F) ∈ G.formAssign ↔ ⟨z, F⟩ ∈ Γ
private def MatchesFull {L P α : Type*} (r : L) (R : Rels L α) (Γ : Ctx L P α) (G : NPG L P α) :
    Prop := G.verts = insert r (labelsRel R) ∧ G.edges = (propGraph R).edges ∧
      ∀ z F, (z, .inp F) ∈ G.formAssign ↔ ⟨z, F⟩ ∈ Γ
private theorem edges_cons_eq {L α : Type*} (u : L) (x : ModalChar α) (v : L) (R : Rels L α) :
    (propGraph R).edges ∪ {(u, x, v), (v, x.conv, u)} = (propGraph (⟨u, x, v⟩ ::ₘ R)).edges := by
  rw [propGraph_cons, Set.union_comm]
private theorem edges_add_eq {L α : Type*} (R₁ R₂ : Rels L α) :
    (propGraph R₁).edges ∪ (propGraph R₂).edges = (propGraph (R₁ + R₂)).edges := by
  rw [propGraph_add]
private theorem fa_add_eq {L P α : Type*} (Γ₁ Γ₂ : Ctx L P α) :
    canonFA Γ₁ ∪ canonFA Γ₂ = canonFA (Γ₁ + Γ₂) := by ext; simp [canonFA, or_and_right, exists_or]
private theorem verts_here_eq {L α : Type*} {r : L} {V : Set L} {R : Rels L α}
    (s : labelsRel R ⊆ V) (t : V ⊆ insert r (labelsRel R)) : V ∪ {r} = insert r (labelsRel R) :=
  Set.Subset.antisymm (Set.union_subset t (by simp)) fun z m =>
    (Set.mem_insert_iff.mp m).elim (Or.inr ∘ Set.mem_singleton_iff.mpr) fun h => Or.inl (s h)
private theorem verts_step_eq {L α : Type*} {u z : L} {x : ModalChar α} {V₁ : Set L}
    {R₁ R₂ : Rels L α} (s₁ : labelsRel R₁ ⊆ V₁) (t₁ : V₁ ⊆ insert u (labelsRel R₁)) :
    V₁ ∪ insert z (labelsRel R₂) ∪ {u, z} = insert u (labelsRel (⟨u, x, z⟩ ::ₘ (R₁ + R₂))) := by
  ext y; simp only [labelsRel_cons, labelsRel_add, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]; refine ⟨fun m => ?_, fun m => ?_⟩
  · rcases m with (m | (rfl | m)) | rfl | rfl
    exacts [(Set.mem_insert_iff.mp (t₁ m)).elim (by tauto) (by tauto),
      by tauto, by tauto, by tauto, by tauto]
  · rcases m with rfl | (rfl | rfl) | m | m
    exacts [by tauto, by tauto, by tauto, Or.inl (Or.inl (s₁ m)), by tauto]
private theorem matchesFull_step {L P α : Type*} {r v : L} {y : ModalChar α} {R₁ R₂ : Rels L α}
    {Γ₁ Γ₂ : Ctx L P α} {G₁ G₂ : NPG L P α} (m₁ : MatchesLHS r R₁ Γ₁ G₁)
    (m₂ : MatchesFull v R₂ Γ₂ G₂) (hrG₂ : r ∉ G₂.verts)
    (hdj : Disjoint (G₁.verts \ {r}) G₂.verts) :
    r ∉ labelsRel R₂ ∧ Disjoint (labelsRel R₁ \ {r}) (insert v (labelsRel R₂)) ∧
      MatchesFull r (⟨r, y, v⟩ ::ₘ (R₁ + R₂)) (Γ₁ + Γ₂) ⟨G₁.verts ∪ G₂.verts ∪ {r, v},
        G₁.edges ∪ G₂.edges ∪ {(r, y, v), (v, y.conv, r)}, G₁.formAssign ∪ G₂.formAssign⟩ := by
  rcases m₁ with ⟨s₁, t₁, e₁, f₁⟩; rcases m₂ with ⟨v₂, e₂, f₂⟩; rw [v₂] at hrG₂ hdj
  exact ⟨fun m => hrG₂ (Set.mem_insert_of_mem _ m),
    Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp hdj ⟨s₁ a.1, a.2⟩ b,
    by dsimp only; rw [v₂, verts_step_eq s₁ t₁],
    by dsimp only; rw [e₁, e₂, edges_add_eq, edges_cons_eq], fun z F => by simp [f₁, f₂]⟩

private theorem relates_of_isLHSPropGraph {L P α : Type*} {r : L} {Δ : LHSSeq P α} {G : NPG L P α}
    (h : IsLHSPropGraph r Δ G) : ∃ R Γ, RelatesLHSTree r Δ R Γ ∧ MatchesLHS r R Γ G := by
  induction h with
  | emp r => exact ⟨0, 0, .zero r, by simp, by simp, by simp [propGraph_zero], by simp⟩
  | inp r A =>
    exact ⟨0, {⟨r, A⟩}, .inp r A, by simp, by simp, by simp [propGraph_zero], by simp [eq_comm]⟩
  | comma _ _ hdj ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, Γ₁, h₁, s₁, t₁, e₁, f₁⟩; rcases ih₂ with ⟨R₂, Γ₂, h₂, s₂, t₂, e₂, f₂⟩
    exact ⟨R₁ + R₂, Γ₁ + Γ₂, .add h₁ h₂ (Set.disjoint_left.mpr fun _ a b =>
      Set.disjoint_left.mp hdj ⟨s₁ a.1, a.2⟩ ⟨s₂ b.1, b.2⟩),
      by rw [labelsRel_add]; exact Set.union_subset_union s₁ s₂, fun z hz => hz.elim
        (fun m => (Set.mem_insert_iff.mp (t₁ m)).elim (· ▸ Set.mem_insert _ _) (by simp [·]))
        (fun m => (Set.mem_insert_iff.mp (t₂ m)).elim (· ▸ Set.mem_insert _ _) (by simp [·])),
      by dsimp only; rw [e₁, e₂, edges_add_eq], fun z F => by simp [f₁, f₂]⟩
  | @nest u v x _ _ hvu huG _ ih =>
    rcases ih with ⟨R₁, Γ₁, h₁, s₁, t₁, e₁, f₁⟩
    exact ⟨⟨u, x, v⟩ ::ₘ R₁, Γ₁, .nest hvu (fun m => huG (s₁ m)) h₁,
      by intro z m; simp at m ⊢; tauto, fun z hz => by
        rcases hz with h | (rfl | rfl)
        exacts [(Set.mem_insert_iff.mp (t₁ h)).elim (by simp [·]) (by simp [·]), by simp, by simp],
      by dsimp only; rw [e₁, edges_cons_eq], f₁⟩
private theorem relates_of_isNestedPropGraph {L P α : Type*} {r : L} {S : FullSeq P α}
    {G : NPG L P α} (h : IsNestedPropGraph r S G) :
    ∃ R Γ q C, RelatesNestedTree r S ⟨R, Γ, q, C⟩ ∧ MatchesFull r R Γ G := by
  induction h with
  | here hL =>
    rcases relates_of_isLHSPropGraph hL with ⟨R, Γ, h₁, s₁, t₁, e₁, f₁⟩
    exact ⟨R, Γ, _, _, .here h₁, verts_here_eq s₁ t₁, e₁, fun z F => by simp [f₁]⟩
  | step hL _ hvu huG₂ hdj ih =>
    rcases relates_of_isLHSPropGraph hL with ⟨R₁, Γ₁, h₁, m₁⟩
    rcases ih with ⟨R₂, Γ₂, q, C, h₂, m₂⟩
    rcases matchesFull_step m₁ m₂ huG₂ hdj with ⟨hrR₂, hd, m⟩
    exact ⟨_, _, q, C, .step h₁ h₂ hvu hrR₂ hd, m⟩

/-- Every `PlaceOutAt` witness induces a matching labeled tree sequent with identical propagation
graph edges and input-formula support. -/
theorem PlaceOutAt.exists_relatesNestedTree {L P α : Type*} {B : Formula P α} {r w : L}
    {Δ : LHSSeq P α} {S : FullSeq P α} {G : NestedPropGraph L P α} (h : PlaceOutAt B r w Δ S G) :
    ∃ R Γ, RelatesNestedTree r S ⟨R, Γ, w, B⟩ ∧ G.verts = insert r (labelsRel R) ∧
      G.edges = (propGraph R).edges ∧ ∀ z F, (z, .inp F) ∈ G.formAssign ↔ ⟨z, F⟩ ∈ Γ := by
  induction h with
  | here hL =>
    rcases relates_of_isLHSPropGraph hL with ⟨R, Γ, h₁, s₁, t₁, e₁, f₁⟩
    exact ⟨R, Γ, .here h₁, verts_here_eq s₁ t₁, e₁, f₁⟩
  | step hL _ hvu huG₂ hdj ih =>
    rcases relates_of_isLHSPropGraph hL with ⟨R₁, Γ₁, h₁, m₁⟩; rcases ih with ⟨R₂, Γ₂, h₂, m₂⟩
    rcases matchesFull_step m₁ m₂ huG₂ hdj with ⟨hrR₂, hd, m⟩
    exact ⟨_, _, .step h₁ h₂ hvu hrR₂ hd, m⟩

private theorem relates_of_addInpLHS {L P α : Type*} {A : Formula P α} {r u : L}
    {Δ Δ' : LHSSeq P α} {G : NPG L P α} (h : AddInpLHS A r u Δ Δ' G) :
    ∃ R Γ, RelatesLHSTree r Δ R Γ ∧ RelatesLHSTree r Δ' R (⟨u, A⟩ ::ₘ Γ) ∧
      MatchesLHS r R Γ G := by
  induction h with
  | here hL =>
    rcases relates_of_isLHSPropGraph hL with ⟨R, Γ, h₁, m₁⟩
    exact ⟨R, Γ, h₁, by simpa [add_comm Γ] using RelatesLHSTree.add h₁ (.inp _ A) (by simp), m₁⟩
  | @step r v _ _ _ _ y _ _ hL₂ _ hvr hrG₁ hdj ih =>
    rcases relates_of_isLHSPropGraph hL₂ with ⟨R₂, Γ₂, h₂, s₂, t₂, e₂, f₂⟩
    rcases ih with ⟨R₁, Γ₁, h₁, h₁', s₁, t₁, e₁, f₁⟩
    have hvR₁ : r ∉ labelsRel R₁ := fun m => hrG₁ (s₁ m)
    have hd : Disjoint (labelsRel R₂ \ {r}) (labelsRel (⟨r, y, v⟩ ::ₘ R₁) \ {r}) :=
      Set.disjoint_left.mpr fun z hz₂ ⟨hzc, hzr⟩ => Set.disjoint_left.mp hdj ⟨s₂ hz₂.1, hz₂.2⟩ <|
        (by simpa [or_assoc] using hzc : z = r ∨ z = v ∨ z ∈ labelsRel R₁).elim (False.elim ∘ hzr)
          fun m => m.elim (Or.inr ∘ Set.mem_singleton_iff.mpr) fun h => Or.inl (s₁ h)
    refine ⟨R₂ + ⟨r, y, v⟩ ::ₘ R₁, Γ₂ + Γ₁, .add h₂ (.nest hvr hvR₁ h₁) hd,
      by simpa [Multiset.add_cons] using RelatesLHSTree.add h₂ (.nest hvr hvR₁ h₁') hd, ?_, ?_,
      by dsimp only; rw [e₂, e₁, edges_cons_eq, edges_add_eq], fun z F => by simp [f₂, f₁]⟩
    · intro z hz; rcases (labelsRel_add R₂ _ ▸ hz) with h | h; · exact Or.inl (s₂ h)
      rcases (by simpa [or_assoc] using h : z = r ∨ z = v ∨ z ∈ labelsRel R₁) with rfl | rfl | h'
      exacts [Or.inr (Or.inr (by simp)), Or.inr (Or.inr (by simp)), Or.inr (Or.inl (s₁ h'))]
    · intro z hz; rcases hz with h | h | (rfl | rfl)
      exacts [(Set.mem_insert_iff.mp (t₂ h)).elim (· ▸ Set.mem_insert _ _) (by simp [·]),
        (Set.mem_insert_iff.mp (t₁ h)).elim (by simp [·]) (by simp [·]), by simp, by simp]

/-- Every `AddInpAt` witness induces matching conclusion and premise labeled tree sequents with
identical propagation graph edges and input-formula support. -/
theorem AddInpAt.exists_relatesNestedTree {L P α : Type*} {A : Formula P α} {r u : L}
    {S S' : FullSeq P α} {G : NestedPropGraph L P α} (h : AddInpAt A r u S S' G) :
    ∃ R Γ q C, RelatesNestedTree r S ⟨R, Γ, q, C⟩ ∧
      RelatesNestedTree r S' ⟨R, ⟨u, A⟩ ::ₘ Γ, q, C⟩ ∧ G.verts = insert r (labelsRel R) ∧
      G.edges = (propGraph R).edges ∧ ∀ z F, (z, .inp F) ∈ G.formAssign ↔ ⟨z, F⟩ ∈ Γ := by
  induction h with
  | inHere hA =>
    rcases relates_of_addInpLHS hA with ⟨R, Γ, h₁, h₁', s₁, t₁, e₁, f₁⟩
    exact ⟨R, Γ, _, _, .here h₁, .here h₁', verts_here_eq s₁ t₁, e₁, fun z F => by simp [f₁]⟩
  | inStepLHS hA hN hvr hrG₂ hdj =>
    rcases relates_of_addInpLHS hA with ⟨R₁, Γ₁, h₁, h₁', m₁⟩
    rcases relates_of_isNestedPropGraph hN with ⟨R₂, Γ₂, q, C, h₂, m₂⟩
    rcases matchesFull_step m₁ m₂ hrG₂ hdj with ⟨hrR₂, hd, m⟩
    exact ⟨_, _, q, C, .step h₁ h₂ hvr hrR₂ hd,
      by simpa [Multiset.cons_add] using RelatesNestedTree.step h₁' h₂ hvr hrR₂ hd, m⟩
  | inStepSub hL _ hvr hrG₂ hdj ih =>
    rcases relates_of_isLHSPropGraph hL with ⟨R₁, Γ₁, h₁, m₁⟩
    rcases ih with ⟨R₂, Γ₂, q, C, h₂, h₂', m₂⟩
    rcases matchesFull_step m₁ m₂ hrG₂ hdj with ⟨hrR₂, hd, m⟩
    exact ⟨_, _, q, C, .step h₁ h₂ hvr hrR₂ hd,
      by simpa [Multiset.add_cons] using RelatesNestedTree.step h₁ h₂' hvr hrR₂ hd, m⟩

private theorem isLHSPropGraph_of_relates {L P α : Type*} {r : L} {Δ : LHSSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} (h : RelatesLHSTree r Δ R Γ) :
    ∃ V, labelsRel R ⊆ V ∧ V ⊆ insert r (labelsRel R) ∧
      IsLHSPropGraph r Δ ⟨V, (propGraph R).edges, canonFA Γ⟩ := by
  induction h with
  | zero r =>
    refine ⟨∅, by simp, by simp, ?_⟩
    convert IsLHSPropGraph.emp r <;> ext p <;> simp [propGraph_zero, canonFA]
  | inp r A => exact ⟨{r}, by simp, by simp, by
      convert IsLHSPropGraph.inp r A <;> ext p <;> simp [propGraph_zero, canonFA, eq_comm]⟩
  | add _ _ hd ih₁ ih₂ =>
    rcases ih₁ with ⟨V₁, s₁, t₁, g₁⟩; rcases ih₂ with ⟨V₂, s₂, t₂, g₂⟩
    refine ⟨V₁ ∪ V₂, by rw [labelsRel_add]; exact Set.union_subset_union s₁ s₂,
      fun z hz => hz.elim (fun m => (Set.mem_insert_iff.mp (t₁ m)).elim (· ▸ Set.mem_insert _ _)
        (by simp [·])) (fun m => (Set.mem_insert_iff.mp (t₂ m)).elim (· ▸ Set.mem_insert _ _)
        (by simp [·])), ?_⟩
    rw [← edges_add_eq, ← fa_add_eq]; exact .comma g₁ g₂ (Set.disjoint_left.mpr fun _ a b =>
      Set.disjoint_left.mp hd ⟨(Set.mem_insert_iff.mp (t₁ a.1)).resolve_left a.2, a.2⟩
        ⟨(Set.mem_insert_iff.mp (t₂ b.1)).resolve_left b.2, b.2⟩)
  | @nest u v x _ R₁ Γ₁ hvu huR _ ih =>
    rcases ih with ⟨V₁, _, t₁, g₁⟩
    refine ⟨V₁ ∪ {u, v}, fun z m => by simp at m ⊢; tauto, fun z hz => by
      rcases hz with m | (rfl | rfl)
      exacts [(Set.mem_insert_iff.mp (t₁ m)).elim (by simp [·]) (by simp [·]),
        by simp, by simp], ?_⟩
    rw [← edges_cons_eq]
    exact IsLHSPropGraph.nest (G := ⟨V₁, (propGraph R₁).edges, canonFA Γ₁⟩) hvu
      (fun m => (Set.mem_insert_iff.mp (t₁ m)).elim hvu.symm huR) g₁
private theorem step_disj_verts {L α : Type*} {r z : L} {V₁ : Set L} {R₁ R₂ : Rels L α}
    (t₁ : V₁ ⊆ insert r (labelsRel R₁)) (hzr : z ≠ r) (hrR₂ : r ∉ labelsRel R₂)
    (hd : Disjoint (labelsRel R₁ \ {r}) (insert z (labelsRel R₂))) :
    r ∉ insert z (labelsRel R₂) ∧ Disjoint (V₁ \ {r}) (insert z (labelsRel R₂)) :=
  ⟨fun m => (Set.mem_insert_iff.mp m).elim hzr.symm hrR₂,
   Set.disjoint_left.mpr fun _ a b =>
     Set.disjoint_left.mp hd ⟨(Set.mem_insert_iff.mp (t₁ a.1)).resolve_left a.2, a.2⟩ b⟩
private theorem placeOutAt_of_relates {L P α : Type*} {r w : L} {S : FullSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} {B : Formula P α} (h : RelatesNestedTree r S ⟨R, Γ, w, B⟩) :
    PlaceOutAt B r w S.prune S ⟨insert r (labelsRel R), (propGraph R).edges, canonFA Γ⟩ := by
  generalize heq : LabeledSequent.mk R Γ w B = Λ at h
  induction h generalizing R Γ with
  | here hL =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases isLHSPropGraph_of_relates hL with ⟨V, s, t, g⟩; rw [← verts_here_eq s t]; exact .here g
  | @step _ z _ _ x _ R₁ R₂ Γ₁ Γ₂ _ hL₁ _ hzu huR₂ hd ih =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases isLHSPropGraph_of_relates hL₁ with ⟨V₁, s₁, t₁, g₁⟩
    rcases step_disj_verts t₁ hzu huR₂ hd with ⟨hr₂, hdj⟩; rw [FullSeq.prune_step]
    have hst := PlaceOutAt.step (G₁ := ⟨V₁, (propGraph R₁).edges, canonFA Γ₁⟩)
      (G₂ := ⟨insert z (labelsRel R₂), (propGraph R₂).edges, canonFA Γ₂⟩) (y := x) g₁ (ih rfl)
      hzu hr₂ hdj
    dsimp only at hst; rwa [verts_step_eq s₁ t₁, edges_add_eq, edges_cons_eq, fa_add_eq] at hst
private theorem isNestedPropGraph_of_relates {L P α : Type*} {r q : L} {S : FullSeq P α}
    {R : Rels L α} {Γ : Ctx L P α} {C : Formula P α} (h : RelatesNestedTree r S ⟨R, Γ, q, C⟩) :
    IsNestedPropGraph r S
      ⟨insert r (labelsRel R), (propGraph R).edges, canonFA Γ ∪ {(q, .outp C)}⟩ := by
  generalize heq : LabeledSequent.mk R Γ q C = Λ at h
  induction h generalizing R Γ with
  | here hL =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases isLHSPropGraph_of_relates hL with ⟨V, s, t, g⟩; rw [← verts_here_eq s t]; exact .here g
  | @step _ z _ _ x _ R₁ R₂ Γ₁ Γ₂ _ hL₁ _ hzu huR₂ hd ih =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases isLHSPropGraph_of_relates hL₁ with ⟨V₁, s₁, t₁, g₁⟩
    rcases step_disj_verts t₁ hzu huR₂ hd with ⟨hr₂, hdj⟩
    have hst := IsNestedPropGraph.step (G₁ := ⟨V₁, (propGraph R₁).edges, canonFA Γ₁⟩)
      (G₂ := ⟨insert z (labelsRel R₂), (propGraph R₂).edges, canonFA Γ₂ ∪ {(q, .outp C)}⟩)
      (x := x) g₁ (ih rfl) hzu hr₂ hdj
    dsimp only at hst; rwa [verts_step_eq s₁ t₁, edges_add_eq, edges_cons_eq, ← Set.union_assoc,
      fa_add_eq] at hst
private theorem AddInpLHS.addLeft {L P α : Type*} {A : Formula P α} {r u : L}
    {Δ₁ Δ₁' Δ₂ : LHSSeq P α} {G₁ G₂ : NPG L P α} (h₁ : AddInpLHS A r u Δ₁ Δ₁' G₁)
    (g₂ : IsLHSPropGraph r Δ₂ G₂) (hd : Disjoint (G₂.verts \ {r}) (G₁.verts \ {r})) :
    AddInpLHS A r u (Δ₂ + Δ₁) (Δ₂ + Δ₁')
      ⟨G₂.verts ∪ G₁.verts, G₂.edges ∪ G₁.edges, G₂.formAssign ∪ G₁.formAssign⟩ := by
  cases h₁ with
  | here g₁ => simpa [add_assoc] using AddInpLHS.here (.comma g₂ g₁ hd)
  | @step _ _ _ _ _ _ _ G_r _ g_r h_s hvr hrG hdj_r =>
    simpa [add_assoc, Set.union_assoc] using AddInpLHS.step
      (.comma g₂ g_r (Set.disjoint_left.mpr fun _ a b =>
        Set.disjoint_left.mp hd a ⟨Or.inl b.1, b.2⟩))
      h_s hvr hrG (Set.disjoint_left.mpr fun z ⟨hzc, hzr⟩ hzv => hzc.elim
        (fun m => Set.disjoint_left.mp hd ⟨m, hzr⟩
          ⟨Or.inr (hzv.elim Or.inl fun e => Or.inr (Or.inr e)), hzr⟩)
        fun m => Set.disjoint_left.mp hdj_r ⟨m, hzr⟩ hzv)

private theorem fill_step_disj {L α : Type*} {r z w : L} {x : ModalChar α} {R₀ R₁ R₂ : Rels L α}
    (hzr : z ≠ r) (hrR₂ : r ∉ labelsRel R₂)
    (hd : Disjoint (labelsRel R₁ \ {r}) (insert z (labelsRel R₂)))
    (hw₂ : w ∈ insert z (labelsRel R₂))
    (hd₀ : Disjoint (labelsRel R₀ \ {w}) (insert r (labelsRel (⟨r, x, z⟩ ::ₘ (R₁ + R₂))))) :
    Disjoint (labelsRel R₀ \ {w}) (insert z (labelsRel R₂)) ∧ r ∉ labelsRel (R₀ + R₂) ∧
      Disjoint (labelsRel R₁ \ {r}) (insert z (labelsRel (R₀ + R₂))) :=
  ⟨hd₀.mono_right fun p hp => (Set.mem_insert_iff.mp hp).elim (by simp [·]) (by simp [·]),
   fun m => (labelsRel_add _ _ ▸ m).elim (fun m₀ => (Classical.em (r = w)).elim
     (fun e => (Set.mem_insert_iff.mp (e ▸ hw₂)).elim hzr.symm hrR₂)
     fun hne => Set.disjoint_left.mp hd₀ ⟨m₀, hne⟩ (Set.mem_insert _ _)) hrR₂,
   Set.disjoint_left.mpr fun p hp₁ hp₂ => (Set.mem_insert_iff.mp hp₂).elim
     (fun e => Set.disjoint_left.mp hd hp₁ (e ▸ Set.mem_insert _ _)) fun m =>
       (labelsRel_add _ _ ▸ m).elim
         (fun m₀ => (Classical.em (p = w)).elim (fun e => Set.disjoint_left.mp hd hp₁ (e ▸ hw₂))
           fun hne => Set.disjoint_left.mp hd₀ ⟨m₀, hne⟩ (by simp [hp₁.1]))
         fun m₂ => Set.disjoint_left.mp hd hp₁ (Set.mem_insert_of_mem _ m₂)⟩

private theorem decompose_outCtx {L P α : Type*} {r w : L} {S : FullSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} {B : Formula P α} (hrel : RelatesNestedTree r S ⟨R, Γ, w, B⟩) :
    ∃ C : OutputCtx P α, C.fillOut 0 B = S ∧ ∀ {S₀ : FullSeq P α} {Λ₀ : LSeq L P α},
      RelatesNestedTree w S₀ Λ₀ → Disjoint (labelsRel Λ₀.rels \ {w}) (insert r (labelsRel R)) →
      RelatesNestedTree r (C.fillFull S₀)
        ⟨Λ₀.rels + R, Λ₀.ctx + Γ, Λ₀.conclLabel, Λ₀.conclForm⟩ := by
  generalize heq : LabeledSequent.mk R Γ w B = Λ at hrel
  induction hrel generalizing R Γ with
  | @here _ Δ_b _ _ _ hL =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨.hole Δ_b, by simp, fun hS₀ hd₀ => by
      simpa [add_comm R, add_comm Γ] using hS₀.addLHSLeft hL
        (Set.disjoint_left.mpr fun _ a b =>
          Set.disjoint_left.mp hd₀ b (Set.mem_insert_of_mem _ a.1))⟩
  | @step _ _ _ Δ₁ x _ _ _ _ _ _ hL₁ hN₂ hzu huR₂ hd ih =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩; rcases ih rfl with ⟨C₂, hC₂, hf₂⟩
    refine ⟨.step Δ₁ x C₂, by simpa using congrArg (FullSeq.step Δ₁ x) hC₂, fun hS₀ hd₀ => ?_⟩
    rcases fill_step_disj hzu huR₂ hd (hN₂.isLabeledTreeSeq.labels_sub (Or.inr rfl)) hd₀ with
      ⟨hd₀₂, hu₀, hd'⟩
    simpa [Multiset.add_cons, add_assoc, add_left_comm] using
      RelatesNestedTree.step hL₁ (hf₂ hS₀ hd₀₂) hzu hu₀ hd'

private theorem OutputCtx.eq_of_fillOut_eq {P α : Type*} {B₁ B₂ : Formula P α} :
    ∀ {C₁ C₂ : OutputCtx P α}, C₁.fillOut 0 B₁ = C₂.fillOut 0 B₂ → C₁ = C₂
  | .hole Δ₁, .hole Δ₂, h => by
    simp only [fillOut_eq, fillFull_hole, add_zero, FullSeq.here.injEq] at h
    exact congrArg OutputCtx.hole h.1
  | .hole _, .step _ _ _, h | .step _ _ _, .hole _, h => by simp [fillOut_eq] at h
  | .step Δ₁ y C₁, .step Δ₂ x C₂, h => by
    simp only [fillOut_eq, fillFull_step, FullSeq.step.injEq] at h
    rcases h with ⟨rfl, rfl, hsub⟩
    exact congrArg (OutputCtx.step _ _) (OutputCtx.eq_of_fillOut_eq hsub)

/-- Every output context $\Sigma\{\ \}$ at root $r$ translates to a labeled tree frame
$(w, \mathcal{R}, \Gamma)$ compatible with filling any fresh nested sequent at hole $w$. -/
theorem OutputCtx.exists_relatesNestedTree {L P α : Type*} [Infinite L] (r : L)
    (C : OutputCtx P α) :
    ∃ (w : L) (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)),
      IsRelTree r R ∧ labelsCtx Γ ⊆ insert r (labelsRel R) ∧ w ∈ insert r (labelsRel R) ∧
      ∀ {S₀ : FullSeq P α} {Λ₀ : LabeledSequent L P α},
        RelatesNestedTree w S₀ Λ₀ → Disjoint (labelsRel Λ₀.rels \ {w}) (insert r (labelsRel R)) →
        RelatesNestedTree r (C.fillFull S₀)
          ⟨Λ₀.rels + R, Λ₀.ctx + Γ, Λ₀.conclLabel, Λ₀.conclForm⟩ := by
  have hb := relatesNestedTree_toLabeledTree r (C.fillOut 0 .bot)
  have hT := hb.isLabeledTreeSeq
  rcases decompose_outCtx hb with ⟨C', hC', hf⟩
  obtain rfl := OutputCtx.eq_of_fillOut_eq hC'
  exact ⟨_, _, _, hT.relTree, fun z hz => hT.labels_sub (Or.inl (Or.inr hz)),
    hT.labels_sub (Or.inr rfl), hf⟩

private def IsLHSCtxFrame {L P α : Type*} (r w : L) (C : LHSCtx P α) (R : Rels L α)
    (Γ : Ctx L P α) : Prop :=
  w ∈ insert r (labelsRel R) ∧
    (∀ {Δ₀ : LHSSeq P α} {R₀ : Rels L α} {Γ₀ : Ctx L P α},
      RelatesLHSTree w Δ₀ R₀ Γ₀ → Disjoint (labelsRel R₀ \ {w}) (insert r (labelsRel R)) →
      RelatesLHSTree r (C.fill Δ₀) (R₀ + R) (Γ₀ + Γ)) ∧
    ∀ D A, RelatesNestedTree r (C.toOutputCtx.fillOut (.inp D) A) ⟨R, ⟨w, D⟩ ::ₘ Γ, w, A⟩

private theorem lhsCtx_of_relates {L P α : Type*} {r : L} (C : LHSCtx P α) {R : Rels L α}
    {Γ : Ctx L P α} (hL : RelatesLHSTree r (C.fill 0) R Γ) : ∃ w, IsLHSCtxFrame r w C R Γ := by
  induction C generalizing r R Γ with
  | hole Δ₀ =>
    have hL' : RelatesLHSTree r Δ₀ R Γ := by simpa using hL
    exact ⟨r, Set.mem_insert _ _, fun h₀ hd₀ => by
        simpa [add_comm _ R, add_comm _ Γ] using RelatesLHSTree.add hL' h₀
          (Set.disjoint_left.mpr fun _ a b =>
            Set.disjoint_left.mp hd₀ b (Set.mem_insert_of_mem _ a.1)),
      fun D A => .here <| by simpa [add_comm Γ] using RelatesLHSTree.add hL' (.inp r D) (by simp)⟩
  | step Δ₀ y sub ih =>
    rcases lhs_add_inv hL rfl with ⟨R₁, Rn, Γ₁, Γ₂, rfl, rfl, hdj, hL₁, hLn⟩
    rcases lhs_nest_inv (Δ₀ := sub.fill 0) (x := y) hLn (by simp [rootInps])
      (by simp [rootNests]) with ⟨z, R₂, hzr, hrR₂, rfl, hL₂⟩
    have hd₁₂ : Disjoint (labelsRel R₁ \ {r}) (insert z (labelsRel R₂)) :=
      Set.disjoint_left.mpr fun p hp₁ hp₂ => Set.disjoint_left.mp hdj hp₁
        ⟨(Set.mem_insert_iff.mp hp₂).elim (by simp [·]) (by simp [·]), hp₁.2⟩
    rcases ih hL₂ with ⟨w, hw₂, hf₂, hp₂⟩
    refine ⟨w, (Set.mem_insert_iff.mp hw₂).elim (by simp [·]) (by simp [·]),
      fun {Δ₀' R₀ Γ₀} h₀ hd₀ => ?_, fun D A => by
        simpa [Multiset.add_cons] using
          RelatesNestedTree.step (x := y) hL₁ (hp₂ D A) hzr hrR₂ hd₁₂⟩
    have hd₀' :
        Disjoint (labelsRel R₀ \ {w}) (insert r (labelsRel (⟨r, y, z⟩ ::ₘ (R₁ + R₂)))) := by
      simpa [Multiset.add_cons] using hd₀
    rcases fill_step_disj (x := y) hzr hrR₂ hd₁₂ hw₂ hd₀' with ⟨hd₀₂, hr₀, hd'⟩
    simpa [Multiset.add_cons, add_assoc, add_left_comm] using
      RelatesLHSTree.add hL₁ (.nest hzr hr₀ (hf₂ h₀ hd₀₂))
        (Set.disjoint_left.mpr fun p hp₁ ⟨mc, hpne⟩ => Set.disjoint_left.mp hd' hp₁ <|
          (by simpa [or_assoc] using mc : p = r ∨ p = z ∨ p ∈ labelsRel (R₀ + R₂)).elim
            (False.elim ∘ hpne) fun m => m.elim (· ▸ Set.mem_insert _ _) (Set.mem_insert_of_mem _))

private def LHSCtx.addLeft {P α : Type*} (Δ_e : LHSSeq P α) : LHSCtx P α → LHSCtx P α
  | .hole Δ₀ => .hole (Δ_e + Δ₀) | .step Δ₀ x C => .step (Δ_e + Δ₀) x C
private def LHSCtx.addRight {P α : Type*} (Δ_e : LHSSeq P α) : LHSCtx P α → LHSCtx P α
  | .hole Δ₀ => .hole (Δ₀ + Δ_e) | .step Δ₀ x C => .step (Δ₀ + Δ_e) x C
private def InputCtx.ofLHSOut {P α : Type*} : LHSCtx P α → Formula P α → InputCtx P α
  | .hole Δ₀, B => .onSpineOut Δ₀ B | .step Δ₀ y lctx, B => .offSpineOut Δ₀ y lctx B
private def InputCtx.ofLHSStep {P α : Type*} :
    LHSCtx P α → ModalChar α → FullSeq P α → InputCtx P α
  | .hole Δ₀, x, S => .onSpineStep Δ₀ x S | .step Δ₀ y lctx, x, S => .offSpineStep Δ₀ y lctx x S
private theorem ofLHSStep_fill {P α : Type*} (C : LHSCtx P α) (x : ModalChar α) (S : FullSeq P α)
    (Δ : LHSSeq P α) : (InputCtx.ofLHSStep C x S).fill Δ = .step (C.fill Δ) x S := by
  cases C <;> rfl
private theorem LHSCtx.fill_addLeft {P α : Type*} (Δ_e : LHSSeq P α) (C : LHSCtx P α)
    (Δ : LHSSeq P α) : (C.addLeft Δ_e).fill Δ = Δ_e + C.fill Δ := by
  cases C <;> simp [LHSCtx.addLeft, add_assoc]
private theorem LHSCtx.fillOut_toOutputCtx_addLeft {P α : Type*} (Δ_e : LHSSeq P α)
    (C : LHSCtx P α) (D : LHSSeq P α) (A : Formula P α) :
    (C.addLeft Δ_e).toOutputCtx.fillFull (.here D A) =
      (OutputCtx.hole Δ_e).fillFull (C.toOutputCtx.fillFull (.here D A)) := by
  cases C <;> simp [LHSCtx.addLeft, add_assoc]
private theorem LHSCtx.fillOut_toOutputCtx_addRight {P α : Type*} (Δ_e : LHSSeq P α)
    (C : LHSCtx P α) (D : LHSSeq P α) (A : Formula P α) :
    (C.addRight Δ_e).toOutputCtx.fillFull (.here D A) =
      (OutputCtx.hole Δ_e).fillFull (C.toOutputCtx.fillFull (.here D A)) := by
  cases C <;> simp [LHSCtx.addRight, add_left_comm, add_comm]

private def IsInputCtxFrame {L P α : Type*} (r w : L) (C : InputCtx P α) (Λb : LSeq L P α) :
    Prop :=
  w ∈ insert r (labelsRel Λb.rels) ∧
    (∀ {Δ₀ : LHSSeq P α} {R₀ : Rels L α} {Γ₀ : Ctx L P α},
      RelatesLHSTree w Δ₀ R₀ Γ₀ → Disjoint (labelsRel R₀ \ {w}) (insert r (labelsRel Λb.rels)) →
      RelatesNestedTree r (C.fill Δ₀) ⟨R₀ + Λb.rels, Γ₀ + Λb.ctx, Λb.conclLabel, Λb.conclForm⟩) ∧
    ∀ D A, RelatesNestedTree r (C.prune.fillOut (.inp D) A) ⟨Λb.rels, ⟨w, D⟩ ::ₘ Λb.ctx, w, A⟩

private theorem frame_ofLHSOut {L P α : Type*} {r w : L} {lctx : LHSCtx P α} {B : Formula P α}
    {R : Rels L α} {Γ : Ctx L P α} (hf : IsLHSCtxFrame r w lctx R Γ) :
    IsInputCtxFrame r w (.ofLHSOut lctx B) ⟨R, Γ, r, B⟩ :=
  ⟨hf.1, fun h₀ hd₀ => by cases lctx <;> exact .here (hf.2.1 h₀ hd₀),
    fun D A => by cases lctx <;> exact hf.2.2 D A⟩
private theorem frame_ofLHSStep {L P α : Type*} {r z w q : L} {lctx : LHSCtx P α} {x : ModalChar α}
    {S : FullSeq P α} {R₁ R₂ : Rels L α} {Γ₁ Γ₂ : Ctx L P α} {B : Formula P α}
    (hf : IsLHSCtxFrame r w lctx R₁ Γ₁) (hN₂ : RelatesNestedTree z S ⟨R₂, Γ₂, q, B⟩)
    (hzr : z ≠ r) (hrR₂ : r ∉ labelsRel R₂)
    (hd : Disjoint (labelsRel R₁ \ {r}) (insert z (labelsRel R₂))) :
    IsInputCtxFrame r w (.ofLHSStep lctx x S) ⟨⟨r, x, z⟩ ::ₘ (R₁ + R₂), Γ₁ + Γ₂, q, B⟩ := by
  rcases hf with ⟨hw₁, hf₁, hp₁⟩
  refine ⟨(Set.mem_insert_iff.mp hw₁).elim (by simp [·]) (by simp [·]),
    fun h₀ hd₀ => ?_, fun D A => ?_⟩
  · have hsub : insert r (labelsRel R₁) ⊆ insert r (labelsRel (⟨r, x, z⟩ ::ₘ (R₁ + R₂))) :=
      fun p hp => (Set.mem_insert_iff.mp hp).elim (by simp [·]) (by simp [·])
    have hd' : Disjoint (labelsRel (_ + R₁) \ {r}) (insert z (labelsRel R₂)) :=
      Set.disjoint_left.mpr fun p ⟨m, hne⟩ mz => (labelsRel_add _ _ ▸ m).elim
        (fun m₀ => (Classical.em (p = w)).elim
          (fun e => Set.disjoint_left.mp hd ⟨(Set.mem_insert_iff.mp (e ▸ hw₁)).resolve_left hne,
            hne⟩ mz)
          fun hpw => Set.disjoint_left.mp hd₀ ⟨m₀, hpw⟩
            (Set.mem_insert_of_mem _
              (by rcases Set.mem_insert_iff.mp mz with rfl | h <;> simp [*])))
        fun m₁ => Set.disjoint_left.mp hd ⟨m₁, hne⟩ mz
    rw [ofLHSStep_fill]; simpa [Multiset.add_cons, add_assoc] using
      RelatesNestedTree.step (x := x) (hf₁ h₀ (hd₀.mono_right hsub)) hN₂ hzr hrR₂ hd'
  · have hd_pr : Disjoint (labelsRel (⟨r, x, z⟩ ::ₘ R₂) \ {r}) (labelsRel R₁ \ {r}) :=
      Set.disjoint_left.mpr fun p ⟨mc, hne⟩ m₁ => Set.disjoint_left.mp hd m₁ <|
        (by simpa [or_assoc] using mc : p = r ∨ p = z ∨ p ∈ labelsRel R₂).elim (False.elim ∘ hne)
          fun h => h.elim (· ▸ Set.mem_insert _ _) (Set.mem_insert_of_mem _)
    have hpr : RelatesNestedTree r ((lctx.addRight (.nest x S.prune)).toOutputCtx.fillFull
        (.here (.inp D) A)) ⟨⟨r, x, z⟩ ::ₘ (R₁ + R₂), ⟨w, D⟩ ::ₘ (Γ₁ + Γ₂), w, A⟩ := by
      rw [LHSCtx.fillOut_toOutputCtx_addRight]
      simpa [add_comm R₂ R₁, add_comm Γ₂, Multiset.add_cons] using
        (hp₁ D A).addLHSLeft (.nest hzr hrR₂ hN₂.toPrune) hd_pr
    cases lctx <;> exact hpr
private theorem frame_deeper {L P α : Type*} {r z w q : L} {Δ₁ : LHSSeq P α} {x : ModalChar α}
    {C₂ : InputCtx P α} {R₁ R₂ : Rels L α} {Γ₁ Γ₂ : Ctx L P α} {B : Formula P α}
    (hL₁ : RelatesLHSTree r Δ₁ R₁ Γ₁) (hf₂ : IsInputCtxFrame z w C₂ ⟨R₂, Γ₂, q, B⟩)
    (hzr : z ≠ r) (hrR₂ : r ∉ labelsRel R₂)
    (hd : Disjoint (labelsRel R₁ \ {r}) (insert z (labelsRel R₂))) :
    IsInputCtxFrame r w (.deeper Δ₁ x C₂) ⟨⟨r, x, z⟩ ::ₘ (R₁ + R₂), Γ₁ + Γ₂, q, B⟩ := by
  rcases hf₂ with ⟨hw₂, hfill, hpr⟩
  refine ⟨(Set.mem_insert_iff.mp hw₂).elim (by simp [·]) (by simp [·]),
    fun h₀ hd₀ => ?_, fun D A => by
      simpa [Multiset.add_cons] using RelatesNestedTree.step (x := x) hL₁ (hpr D A) hzr hrR₂ hd⟩
  rcases fill_step_disj (x := x) hzr hrR₂ hd hw₂ hd₀ with ⟨hd₀₂, hr₀, hd'⟩
  simpa [Multiset.add_cons, add_assoc, add_left_comm] using
    RelatesNestedTree.step (x := x) hL₁ (hfill h₀ hd₀₂) hzr hr₀ hd'

private theorem inputCtx_of_relates {L P α : Type*} {r : L} (C : InputCtx P α) {Λb : LSeq L P α}
    (hb : RelatesNestedTree r (C.fill 0) Λb) : ∃ w, IsInputCtxFrame r w C Λb := by
  induction C generalizing r Λb with
  | onSpineOut Δ₀ _ =>
    cases hb with | here hL => exact (lhsCtx_of_relates (.hole Δ₀) hL).imp fun _ => frame_ofLHSOut
  | offSpineOut Δ₀ y lctx _ =>
    cases hb with | here hL =>
      exact (lhsCtx_of_relates (.step Δ₀ y lctx) hL).imp fun _ => frame_ofLHSOut
  | onSpineStep Δ₀ _ _ =>
    cases hb with | step hL₁ hN₂ hzr hrR₂ hd =>
      exact (lhsCtx_of_relates (.hole Δ₀) hL₁).imp fun _ hf => frame_ofLHSStep hf hN₂ hzr hrR₂ hd
  | offSpineStep Δ₀ y lctx _ _ =>
    cases hb with | step hL₁ hN₂ hzr hrR₂ hd =>
      exact (lhsCtx_of_relates (.step Δ₀ y lctx) hL₁).imp fun _ hf =>
        frame_ofLHSStep hf hN₂ hzr hrR₂ hd
  | deeper _ _ _ ih =>
    cases hb with | step hL₁ hN₂ hzr hrR₂ hd =>
      exact (ih hN₂).imp fun _ hf₂ => frame_deeper hL₁ hf₂ hzr hrR₂ hd

/-- Every input context $\Sigma\{\ \}$ at root $r$ translates to a labeled tree sequent
$(w, \mathcal{R}, \Gamma, q, C_{\mathrm{out}})$ compatible with filling any fresh LHS-sequent at
hole $w$ and output pruning. -/
theorem InputCtx.exists_relatesNestedTree {L P α : Type*} [Infinite L] (r : L) (C : InputCtx P α) :
    ∃ (w q : L) (C_out : Formula P α) (R : Multiset (RelAtom L α))
      (Γ : Multiset (LabeledFormula L P α)),
      IsLabeledTreeSeq r ⟨R, Γ, q, C_out⟩ ∧ w ∈ insert r (labelsRel R) ∧
      (∀ {Δ₀ : LHSSeq P α} {R₀ : Multiset (RelAtom L α)} {Γ₀ : Multiset (LabeledFormula L P α)},
        RelatesLHSTree w Δ₀ R₀ Γ₀ → Disjoint (labelsRel R₀ \ {w}) (insert r (labelsRel R)) →
        RelatesNestedTree r (C.fill Δ₀) ⟨R₀ + R, Γ₀ + Γ, q, C_out⟩) ∧
      ∀ D A, RelatesNestedTree r (C.prune.fillOut (.inp D) A) ⟨R, ⟨w, D⟩ ::ₘ Γ, w, A⟩ := by
  have hb := relatesNestedTree_toLabeledTree r (C.fill 0)
  rcases inputCtx_of_relates C hb with ⟨w, hw, hf, hp⟩
  exact ⟨w, _, _, _, _, hb.isLabeledTreeSeq, hw, hf, hp⟩

private def DecompLHS {L P α : Type*} (r w : L) (Δ : LHSSeq P α) (R : Rels L α) (Γ : Ctx L P α) :
    Prop :=
  ∃ (C : LHSCtx P α) (V : Set L), labelsRel R ⊆ V ∧ V ⊆ insert r (labelsRel R) ∧
    IsLHSCtxFrame r w C R Γ ∧
    ∀ A, AddInpLHS A r w Δ (C.fill (.inp A)) ⟨V, (propGraph R).edges, canonFA Γ⟩
private theorem decompLHS_here {L P α : Type*} {r w : L} {Δ : LHSSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} (hL : RelatesLHSTree r Δ R Γ) (hwr : w = r) : DecompLHS r w Δ R Γ := by
  subst hwr; rcases isLHSPropGraph_of_relates hL with ⟨V, s, t, g⟩
  exact ⟨.hole _, V, s, t, ⟨Set.mem_insert _ _, fun h₀ hd₀ => by
      simpa [add_comm _ R, add_comm _ Γ] using RelatesLHSTree.add hL h₀
        (Set.disjoint_left.mpr fun _ a b =>
          Set.disjoint_left.mp hd₀ b (Set.mem_insert_of_mem _ a.1)),
    fun D A => .here <| by simpa [add_comm Γ] using RelatesLHSTree.add hL (.inp w D) (by simp)⟩,
    fun _ => .here g⟩
private theorem decompLHS_add {L P α : Type*} {r w : L} {Δa Δb : LHSSeq P α} {Ra Rb : Rels L α}
    {Γa Γb : Ctx L P α} (ha : RelatesLHSTree r Δa Ra Γa) (hb : DecompLHS r w Δb Rb Γb)
    (hd : Disjoint (labelsRel Ra \ {r}) (labelsRel Rb \ {r})) :
    DecompLHS r w (Δa + Δb) (Ra + Rb) (Γa + Γb) := by
  rcases hb with ⟨Cb, Vb, sb, tb, ⟨hwb, hfb, hpb⟩, gb⟩
  rcases isLHSPropGraph_of_relates ha with ⟨Va, sa, ta, ga⟩
  refine ⟨Cb.addLeft Δa, Va ∪ Vb, by rw [labelsRel_add]; exact Set.union_subset_union sa sb,
    fun z hz => hz.elim (fun m => (Set.mem_insert_iff.mp (ta m)).elim (· ▸ Set.mem_insert _ _)
      (by simp [·])) (fun m => (Set.mem_insert_iff.mp (tb m)).elim (· ▸ Set.mem_insert _ _)
      (by simp [·])),
    ⟨(Set.mem_insert_iff.mp hwb).elim (by simp [·]) (by simp [·]), fun h₀ hd₀ => ?_,
      fun D A => by simp only [fillOut_eq]; rw [LHSCtx.fillOut_toOutputCtx_addLeft]
                    simpa [Multiset.add_cons] using (hpb D A).addLHSLeft ha hd⟩,
    fun A => by rw [LHSCtx.fill_addLeft, ← edges_add_eq, ← fa_add_eq]
                exact (gb A).addLeft ga (Set.disjoint_left.mpr fun _ a b =>
                  Set.disjoint_left.mp hd ⟨(Set.mem_insert_iff.mp (ta a.1)).resolve_left a.2, a.2⟩
                    ⟨(Set.mem_insert_iff.mp (tb b.1)).resolve_left b.2, b.2⟩)⟩
  have hsub : insert r (labelsRel Rb) ⊆ insert r (labelsRel (Ra + Rb)) :=
    fun p hp => (Set.mem_insert_iff.mp hp).elim (by simp [·]) (by simp [·])
  have hd' : Disjoint (labelsRel Ra \ {r}) (labelsRel (_ + Rb) \ {r}) :=
    Set.disjoint_left.mpr fun p hpa ⟨m, hpr⟩ => (labelsRel_add _ _ ▸ m).elim
      (fun m₀ => (Classical.em (p = w)).elim
        (fun e => Set.disjoint_left.mp hd hpa ⟨(Set.mem_insert_iff.mp (e ▸ hwb)).resolve_left hpr,
          hpr⟩)
        fun hne => Set.disjoint_left.mp hd₀ ⟨m₀, hne⟩ (by simp [hpa.1]))
      fun mb => Set.disjoint_left.mp hd hpa ⟨mb, hpr⟩
  rw [LHSCtx.fill_addLeft]
  simpa [add_assoc, add_left_comm] using RelatesLHSTree.add ha (hfb h₀ (hd₀.mono_right hsub)) hd'
private theorem decompose_lhsCtx {L P α : Type*} {r w : L} {Δ : LHSSeq P α} {R : Rels L α}
    {Γ : Ctx L P α} (hL : RelatesLHSTree r Δ R Γ) (hw : w ∈ insert r (labelsRel R)) :
    DecompLHS r w Δ R Γ := by
  induction hL with
  | zero r₀ => exact decompLHS_here (.zero r₀) (by simpa using hw)
  | inp r₀ F => exact decompLHS_here (.inp r₀ F) (by simpa using hw)
  | @nest r₀ z y _ R₁ _ hzr hrR₁ h₁ ih =>
    by_cases hwr : w = r₀
    · exact decompLHS_here (.nest hzr hrR₁ h₁) hwr
    · have hw₁ : w ∈ insert z (labelsRel R₁) :=
        (by simpa [or_assoc, hwr] using hw : w = z ∨ w ∈ labelsRel R₁).elim
          (· ▸ Set.mem_insert _ _) (Set.mem_insert_of_mem _)
      rcases ih hw₁ with ⟨C₁, V₁, _, t₁, ⟨_, hf₁, hp₁⟩, g₁⟩
      refine ⟨.step 0 y C₁, V₁ ∪ {r₀, z}, fun q m => by simp at m ⊢; tauto, fun q hq => by
          rcases hq with m | (rfl | rfl)
          exacts [(Set.mem_insert_iff.mp (t₁ m)).elim (by simp [·]) (by simp [·]),
            by simp, by simp],
        ⟨hw, fun {Δ₀ R₀ Γ₀} h₀ hd₀ => ?_, fun D A => by
          simpa using RelatesNestedTree.step (x := y) (.zero r₀) (hp₁ D A) hzr hrR₁ (by simp)⟩,
        fun A => ?_⟩
      · have hd₀' : Disjoint (labelsRel R₀ \ {w})
            (insert r₀ (labelsRel (⟨r₀, y, z⟩ ::ₘ ((0 : Rels L α) + R₁)))) := by simpa using hd₀
        rcases fill_step_disj (x := y) hzr hrR₁ (by simp) hw₁ hd₀' with ⟨hd₀₁, hr₀, _⟩
        simpa [Multiset.add_cons] using RelatesLHSTree.nest hzr hr₀ (hf₁ h₀ hd₀₁)
      · have g₀ : IsLHSPropGraph r₀ (0 : LHSSeq P α) ⟨∅, (propGraph 0).edges, canonFA 0⟩ :=
          by convert IsLHSPropGraph.emp r₀ <;> ext p <;> simp [propGraph_zero, canonFA]
        have hd' := AddInpLHS.step (y := y) g₀ (g₁ A) hzr
          (fun m => (Set.mem_insert_iff.mp (t₁ m)).elim hzr.symm hrR₁) (by simp)
        simp only [zero_add, Set.empty_union] at hd'; convert hd' using 2
        exacts [(lhsFill_step 0 y C₁ (.inp A)).trans (zero_add _),
          (edges_cons_eq r₀ y z R₁).symm.trans (by simp), by ext; simp [canonFA]]
  | @add _ Δ₁ _ R₁ R₂ Γ₁ Γ₂ h₁ h₂ hd ih₁ ih₂ =>
    rcases (by simpa [or_assoc] using hw : w ∈ insert _ (labelsRel R₁) ∨ w ∈ labelsRel R₂) with
      m₁ | m₂
    · rcases decompLHS_add h₂ (ih₁ m₁) hd.symm with ⟨C, V, s, t, ⟨_, hf, hp⟩, g⟩
      exact ⟨C, V, by simpa [add_comm R₂] using s, by simpa [add_comm R₂] using t,
        ⟨hw, fun h₀ hd₀ => by
            simpa [add_comm R₂, add_comm Γ₂] using hf h₀ (by simpa [add_comm R₂] using hd₀),
          fun D A => by simpa [add_comm R₂, add_comm Γ₂] using hp D A⟩,
        fun A => by simpa [add_comm _ Δ₁, add_comm R₂, add_comm Γ₂] using g A⟩
    · exact decompLHS_add h₁ (ih₂ (Set.mem_insert_of_mem _ m₂)) hd

private theorem addInpAt_of_relates {L P α : Type*} (A : Formula P α) {r u q : L} {S : FullSeq P α}
    {R : Rels L α} {Γ : Ctx L P α} {C : Formula P α} (h : RelatesNestedTree r S ⟨R, Γ, q, C⟩)
    (hu : u ∈ insert r (labelsRel R)) :
    ∃ S', RelatesNestedTree r S' ⟨R, ⟨u, A⟩ ::ₘ Γ, q, C⟩ ∧
      AddInpAt A r u S S'
        ⟨insert r (labelsRel R), (propGraph R).edges, canonFA Γ ∪ {(q, .outp C)}⟩ := by
  generalize heq : LabeledSequent.mk R Γ q C = Λ at h
  induction h generalizing R Γ with
  | here hL =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases decompose_lhsCtx hL hu with ⟨lctx, V, s, t, ⟨_, hf, _⟩, g⟩
    exact ⟨.here (lctx.fill (.inp A)) C, .here (by simpa using hf (.inp u A) (by simp)),
      by rw [← verts_here_eq s t]; exact .inHere (g A)⟩
  | @step r₀ z _ _ y _ R₁ R₂ Γ₁ Γ₂ _ hL₁ hN₂ hzr hrR₂ hd ih =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    have hsplit : u ∈ insert r₀ (labelsRel R₁) ∨ u ∈ insert z (labelsRel R₂) := by
      rcases (by simpa [or_assoc] using hu :
        u = r₀ ∨ u = z ∨ u ∈ labelsRel R₁ ∨ u ∈ labelsRel R₂) with rfl | rfl | m | m <;> simp [*]
    rcases hsplit with hu₁ | hu₂
    · rcases decompose_lhsCtx hL₁ hu₁ with ⟨lctx, V₁, s₁, t₁, ⟨_, hf₁, _⟩, g₁⟩
      rcases step_disj_verts t₁ hzr hrR₂ hd with ⟨hr₂, hdj⟩
      have h₁' : RelatesLHSTree r₀ (lctx.fill (.inp A)) R₁ (⟨u, A⟩ ::ₘ Γ₁) := by
        simpa using hf₁ (.inp u A) (by simp)
      refine ⟨.step (lctx.fill (.inp A)) y _,
        by simpa [Multiset.cons_add] using RelatesNestedTree.step (x := y) h₁' hN₂ hzr hrR₂ hd, ?_⟩
      have hst := AddInpAt.inStepLHS (G₁ := ⟨V₁, (propGraph R₁).edges, canonFA Γ₁⟩)
        (G₂ := ⟨insert z (labelsRel R₂), (propGraph R₂).edges, canonFA Γ₂ ∪ {(q, .outp C)}⟩)
        (y := y) (g₁ A) (isNestedPropGraph_of_relates hN₂) hzr hr₂ hdj
      dsimp only at hst; rwa [verts_step_eq s₁ t₁, edges_add_eq, edges_cons_eq, ← Set.union_assoc,
        fa_add_eq] at hst
    · rcases isLHSPropGraph_of_relates hL₁ with ⟨V₁, s₁, t₁, g₁⟩
      rcases step_disj_verts t₁ hzr hrR₂ hd with ⟨hr₂, hdj⟩; rcases ih hu₂ rfl with ⟨S₂', h₂', g₂⟩
      refine ⟨.step _ y S₂',
        by simpa [Multiset.add_cons] using RelatesNestedTree.step (x := y) hL₁ h₂' hzr hrR₂ hd, ?_⟩
      have hst := AddInpAt.inStepSub (G₁ := ⟨V₁, (propGraph R₁).edges, canonFA Γ₁⟩)
        (G₂ := ⟨insert z (labelsRel R₂), (propGraph R₂).edges, canonFA Γ₂ ∪ {(q, .outp C)}⟩)
        (y := y) g₁ g₂ hzr hr₂ hdj
      dsimp only at hst; rwa [verts_step_eq s₁ t₁, edges_add_eq, edges_cons_eq, ← Set.union_assoc,
        fa_add_eq] at hst

private theorem decompose_inpCtx {L P α : Type*} {r w q : L} {R : Rels L α} {Γ : Ctx L P α}
    {B : Formula P α} (hT : IsLabeledTreeSeq r ⟨R, Γ, q, B⟩) (hw : w ∈ insert r (labelsRel R)) :
    ∃ C : InputCtx P α, IsInputCtxFrame r w C ⟨R, Γ, q, B⟩ := by
  rcases exists_relatesNestedTree hT with ⟨_, hrel⟩
  generalize heq : LabeledSequent.mk R Γ q B = Λ at hrel
  induction hrel generalizing R Γ with
  | here hL =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    rcases decompose_lhsCtx hL hw with ⟨lctx, _, _, _, hfr, _⟩
    exact ⟨.ofLHSOut lctx B, frame_ofLHSOut hfr⟩
  | @step r₀ z _ Δ₁ x S₂ R₁ R₂ _ _ _ hL₁ hN₂ hzr hrR₂ hd ih =>
    rcases LabeledSequent.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩
    have hsplit : w ∈ insert r₀ (labelsRel R₁) ∨ w ∈ insert z (labelsRel R₂) := by
      rcases (by simpa [or_assoc] using hw :
        w = r₀ ∨ w = z ∨ w ∈ labelsRel R₁ ∨ w ∈ labelsRel R₂) with rfl | rfl | m | m <;> simp [*]
    rcases hsplit with hw₁ | hw₂
    · rcases decompose_lhsCtx hL₁ hw₁ with ⟨lctx, _, _, _, hfr, _⟩
      exact ⟨.ofLHSStep lctx x S₂, frame_ofLHSStep hfr hN₂ hzr hrR₂ hd⟩
    · rcases ih hN₂.isLabeledTreeSeq hw₂ rfl with ⟨C₂, hf₂⟩
      exact ⟨.deeper Δ₁ x C₂, frame_deeper hL₁ hf₂ hzr hrR₂ hd⟩

private theorem reachesIn_cons {L α : Type*} (b : RelAtom L α) {R : Rels L α} {y z : L}
    (hr : ReachesIn R y z) : ReachesIn (b ::ₘ R) y z := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hs _ ih =>
    rcases hs with ⟨c, hc, e₁, e₂⟩; exact .head ⟨c, Multiset.mem_cons_of_mem hc, e₁, e₂⟩ ih
private theorem IsRelTree.reaches_of_mem {L α : Type*} {r : L} {R : Rels L α} (h : IsRelTree r R) :
    ∀ z ∈ insert r (labelsRel R), ReachesIn R r z := by
  induction h with
  | empty => intro z hz; rcases (by simpa using hz : z = r) with rfl; exact .refl
  | @addLeaf R' w u x _ hw _ ih =>
    intro z hz; rcases (by simpa [or_assoc] using hz : z = r ∨ z = w ∨ z = u ∨ z ∈ labelsRel R')
      with e₁ | e₂ | e₃ | hm
    · rw [e₁]; exact .refl
    · rw [e₂]; exact reachesIn_cons _ (ih w hw)
    · rw [e₃]; exact (reachesIn_cons _ (ih w hw)).tail ⟨⟨w, x, u⟩, by simp, rfl, rfl⟩
    · exact reachesIn_cons _ (ih z (Set.mem_insert_of_mem _ hm))
private theorem src_mem_of_cons_relTree {L α : Type*} {r w u : L} {x : ModalChar α} {R : Rels L α}
    (hT : IsRelTree r (⟨w, x, u⟩ ::ₘ R)) : w ∈ insert r (labelsRel R) := by
  by_contra hw
  have hcl : ∀ {y z}, y ∈ insert r (labelsRel R) → ReachesIn (⟨w, x, u⟩ ::ₘ R) y z →
      z ∈ insert r (labelsRel R) := fun hy hr => by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact hy
    | head hs _ ih =>
      rcases hs with ⟨a, ha, rfl, rfl⟩; rcases Multiset.mem_cons.mp ha with rfl | haR
      exacts [absurd hy hw, ih (Set.mem_insert_of_mem _ ⟨a, haR, Or.inr rfl⟩)]
  exact hw (hcl (Set.mem_insert _ _) (hT.reaches_of_mem w (by simp)))
private theorem fresh_edge_disj {L α : Type*} {r w u : L} {x : ModalChar α} {R : Rels L α}
    (hu : u ∉ insert r (labelsRel R)) :
    Disjoint (labelsRel ({⟨w, x, u⟩} : Rels L α) \ {w}) (insert r (labelsRel R)) :=
  Set.disjoint_left.mpr fun z ⟨m, hzw⟩ hzr =>
    hu ((by simpa [labelsRel_singleton] using m : z = w ∨ z = u).resolve_left hzw ▸ hzr)
private theorem zero_rel_disj {L α : Type*} (w r : L) (R : Rels L α) :
    Disjoint (labelsRel (0 : Rels L α) \ {w}) (insert r (labelsRel R)) := by simp

private theorem rcalcTreeDerivAt_nat_to_ncalc {P α : Type*} {𝒜 : Set (AxiomSchema α)} {r h : ℕ}
    {S : FullSeq P α} {Λ : LSeq ℕ P α} (hd : RCalcTreeDerivAt 𝒜 r h Λ)
    (hrel : RelatesNestedTree r S Λ) : NCalcDerivAt 𝒜 h S := by
  have peel : ∀ {w q : ℕ} {F B : Formula P α} {R : Rels ℕ α} {Γ : Ctx ℕ P α},
      IsLabeledTreeSeq r ⟨R, ⟨w, F⟩ ::ₘ Γ, q, B⟩ →
      IsLabeledTreeSeq r ⟨R, Γ, q, B⟩ ∧ w ∈ insert r (labelsRel R) := fun hT =>
    ⟨⟨hT.relTree, fun z hz => hT.labels_sub (by
      rcases hz with (h | h) | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr (by simp [h])), Or.inr h])⟩,
      hT.labels_sub (Or.inl (Or.inr (by simp)))⟩
  have inpS : ∀ {k w q F B} {R : Rels ℕ α} {Γ : Ctx ℕ P α} {S₀},
      IsLabeledTreeSeq r ⟨R, ⟨w, F⟩ ::ₘ Γ, q, B⟩ →
      RelatesNestedTree r S₀ ⟨R, ⟨w, F⟩ ::ₘ Γ, q, B⟩ →
      (∀ C : InputCtx P α, IsInputCtxFrame r w C ⟨R, Γ, q, B⟩ → NCalcDerivAt 𝒜 k (C.fill (.inp F)))
      → NCalcDerivAt 𝒜 k S₀ := fun hT hr hk => by
    rcases decompose_inpCtx (peel hT).1 (peel hT).2 with ⟨C, hfr⟩
    rw [← RelatesNestedTree.unique (by simpa using hfr.2.1 (.inp _ _) (zero_rel_disj _ _ _)) hr]
    exact hk C hfr
  induction hd generalizing S with
  | @id R _ w p hT =>
    rcases exists_relatesNestedTree (peel hT).1 with ⟨_, hrel₀⟩
    rcases decompose_outCtx hrel₀ with ⟨C, _, hf⟩
    rw [← RelatesNestedTree.unique
      (by simpa using hf (.here (A := .atom p) (.inp w (.atom p))) (zero_rel_disj w r R)) hrel]
    exact .id C p
  | botL hT => exact inpS hT hrel fun C _ => .botIn C
  | @serD _ R _ w u _ x _ hT hser hfresh hd' ih =>
    have hw := src_mem_of_cons_relTree hd'.isLabeledTreeSeq.relTree
    have hu : u ∉ insert r (labelsRel R) := hT.labels_eq ▸ hfresh
    rcases decompose_inpCtx hT hw with ⟨C, _, hf, _⟩
    rw [← RelatesNestedTree.unique (by simpa using hf (.zero w) (zero_rel_disj w r R)) hrel]
    have hp := hf (RelatesLHSTree.nest (z := u) (x := x) (fun e => hu (e ▸ hw)) (by simp) (.zero u))
      (fresh_edge_disj hu)
    exact .serD C hser (ih (by simpa using hp))
  | @orL _ _ R _ w _ A B _ hT _ _ ih₁ ih₂ =>
    exact inpS hT hrel fun C ⟨_, hf, _⟩ =>
      have p₁ := hf (.inp w A) (zero_rel_disj w r R); have p₂ := hf (.inp w B) (zero_rel_disj w r R)
      .orIn C (ih₁ (by simpa using p₁)) (ih₂ (by simpa using p₂))
  | @orR₁ _ R _ w A₁ A₂ _ _ ih =>
    rcases decompose_outCtx hrel with ⟨C, hC, hf⟩; rw [← hC]
    have hp := hf (.here (A := A₁) (.zero w)) (zero_rel_disj w r R)
    exact .orOut₁ C A₂ (ih (by simpa using hp))
  | @orR₂ _ R _ w A₂ A₁ _ _ ih =>
    rcases decompose_outCtx hrel with ⟨C, hC, hf⟩; rw [← hC]
    have hp := hf (.here (A := A₂) (.zero w)) (zero_rel_disj w r R)
    exact .orOut₂ C A₁ (ih (by simpa using hp))
  | @andL _ R _ w _ A B _ hT _ ih =>
    exact inpS hT hrel fun C ⟨_, hf, _⟩ =>
      have hp := hf (.add (.inp w A) (.inp w B) (by simp)) (zero_rel_disj w r R)
      .andIn C (ih (by simpa [Multiset.add_cons] using hp))
  | @andR _ _ R _ w A B _ _ _ ih₁ ih₂ =>
    rcases decompose_outCtx hrel with ⟨C, hC, hf⟩; rw [← hC]
    have p₁ := hf (.here (A := A) (.zero w)) (zero_rel_disj w r R)
    have p₂ := hf (.here (A := B) (.zero w)) (zero_rel_disj w r R)
    exact .andOut C (ih₁ (by simpa using p₁)) (ih₂ (by simpa using p₂))
  | @impL _ _ R _ w _ A B _ hT _ _ ih₁ ih₂ =>
    exact inpS hT hrel fun C ⟨_, hf, hp⟩ =>
      have p₂ := hf (.inp w B) (zero_rel_disj w r R)
      .impIn C (ih₁ (hp (A.imp B) A)) (ih₂ (by simpa using p₂))
  | @impR _ R _ w A B _ _ ih =>
    rcases decompose_outCtx hrel with ⟨C, hC, hf⟩; rw [← hC]
    have hp := hf (.here (A := B) (.inp w A)) (zero_rel_disj w r R)
    exact .impOut C (ih (by simpa using hp))
  | @diaL _ R _ w u _ x A _ hT hfresh _ ih =>
    have hw := (peel hT).2; have hu : u ∉ insert r (labelsRel R) := hT.labels_eq ▸ hfresh
    exact inpS hT hrel fun C ⟨_, hf, _⟩ =>
      have hp := hf (RelatesLHSTree.nest (z := u) (x := x) (fun e => hu (e ▸ hw)) (by simp)
        (.inp u A)) (fresh_edge_disj hu)
      .diaIn C (ih (by simpa using hp))
  | @boxR _ R _ w u x A hT hfresh _ ih =>
    have hw : w ∈ insert r (labelsRel R) := hT.labels_sub (Or.inr rfl)
    have hu : u ∉ insert r (labelsRel R) := hT.labels_eq ▸ hfresh
    rcases decompose_outCtx hrel with ⟨C, hC, hf⟩; rw [← hC]
    have hp := hf (RelatesNestedTree.step (x := x) (.zero w) (.here (A := A) (.zero u))
      (fun e => hu (e ▸ hw)) (by simp) (by simp)) (fresh_edge_disj hu)
    exact .boxOut C (ih (by simpa using hp))
  | @propDia _ R _ _ _ _ _ _ hp hd' ih =>
    rcases exists_relatesNestedTree hd'.isLabeledTreeSeq with ⟨S', hrel'⟩
    have p₁ := placeOutAt_of_relates hrel; have p₂ := placeOutAt_of_relates hrel'
    rw [RelatesLHSTree.unique hrel'.toPrune hrel.toPrune] at p₂
    exact .propDia p₁ p₂
      (HasPropPathInGraph.of_edges_eq (G₁ := propGraph R)
        (G₂ := ⟨insert r (labelsRel R), (propGraph R).edges⟩) rfl hp) (ih hrel')
  | @propBox _ R _ w u _ x A _ _ hp hd' ih =>
    have hu : u ∈ insert r (labelsRel R) :=
      hd'.isLabeledTreeSeq.labels_sub (Or.inl (Or.inr (by simp)))
    rcases addInpAt_of_relates A hrel hu with ⟨S', hrel', hAdd⟩
    exact .propBox hAdd (Or.inl ⟨w, A.box x, by simp, rfl⟩)
      (HasPropPathInGraph.of_edges_eq (G₁ := propGraph R)
        (G₂ := ⟨insert r (labelsRel R), (propGraph R).edges⟩) rfl hp)
      (ih (by simpa [Multiset.cons_swap] using hrel'))

/-- Every derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ of a labeled tree sequent transforms
without height increase into a derivation in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDerivAt_to_ncalcDerivLe {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {w : L} {h : ℕ}
    {S : FullSeq P α} {Λ : LabeledSequent L P α} (hd : RCalcDerivAt 𝒜 h Λ)
    (hrel : RelatesNestedTree w S Λ) : NCalcDerivLe 𝒜 h S := by
  have hrel₀ := relatesNestedTree_toLabeledTree (0 : ℕ) S
  rcases hrel.exists_mapLabel hrel₀ with ⟨f, _, heq⟩
  rcases rcalcTreeDerivLe_of_derivAt hrel₀.isLabeledTreeSeq (heq ▸ rcalcDerivAt_mapLabel hd f) with
    ⟨h', hh', ht⟩
  exact ⟨h', hh', rcalcTreeDerivAt_nat_to_ncalc ht hrel₀⟩

private theorem rcalc_sub_ctx_unbounded {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Rels L α} {Γ₁ Γ₂ : Ctx L P α} {q : L} {C : Formula P α} (hsub : ∀ lf ∈ Γ₁, lf ∈ Γ₂)
    (hd : RCalcDeriv 𝒜 ⟨R, Γ₁, q, C⟩) : RCalcDeriv 𝒜 ⟨R, Γ₂, q, C⟩ := by
  classical
  have hwk : RCalcDeriv 𝒜 ⟨R, Γ₂ + Γ₁, q, C⟩ := by
    simpa [add_comm Γ₁] using rcalc_wk_admiss (R' := 0) (Γ' := Γ₂) hd
  suffices ∀ M : Ctx L P α, (∀ lf ∈ M, lf ∈ Γ₂) →
      RCalcDeriv 𝒜 ⟨R, Γ₂ + M, q, C⟩ → RCalcDeriv 𝒜 ⟨R, Γ₂, q, C⟩ from this Γ₁ hsub hwk
  intro M; induction M using Multiset.induction_on with
  | empty => intro _ d; simpa using d
  | cons a M' ih =>
    intro hm d; have ha : a ∈ Γ₂ := hm a (Multiset.mem_cons_self _ _)
    refine ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb)) ?_
    have d' : RCalcDeriv 𝒜 ⟨R, a ::ₘ a ::ₘ (Γ₂.erase a + M'), q, C⟩ := by
      rwa [← Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase ha]
    simpa [← Multiset.cons_add, Multiset.cons_erase ha] using rcalc_ctrForm_admiss d'

private theorem ncalcDerivAt_to_rcalc_nat {P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {S : FullSeq P α} (hd : NCalcDerivAt 𝒜 h S) :
    ∀ {r : ℕ} {Λ : LSeq ℕ P α}, RelatesNestedTree r S Λ → RCalcDeriv 𝒜 Λ := by
  classical
  have tr : ∀ {r' r : ℕ} {S₀ : FullSeq P α} {Λ' Λ : LSeq ℕ P α},
      RelatesNestedTree r' S₀ Λ' → RelatesNestedTree r S₀ Λ → RCalcDeriv 𝒜 Λ' → RCalcDeriv 𝒜 Λ :=
    fun h₁ h₂ ⟨k, dk⟩ =>
      let ⟨f, _, hf⟩ := h₁.exists_mapLabel h₂; ⟨k, hf ▸ rcalcDerivAt_mapLabel dk f⟩
  induction hd with
  | id C p =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hc := hf (.here (A := .atom p) (.inp w (.atom p))) (zero_rel_disj w 0 R)
    exact tr (by simpa using hc) hr ⟨0, .id _ _ _ _⟩
  | botIn C =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, _⟩
    have hc := hf (.inp w .bot) (zero_rel_disj w 0 R)
    exact tr (by simpa using hc) hr ⟨0, .botL _ _ _ _ _⟩
  | @andIn _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, _⟩
    have hp := hf (.add (.inp w A₁) (.inp w A₂) (by simp)) (zero_rel_disj w 0 R)
    have hc := hf (.inp w (A₁.and A₂)) (zero_rel_disj w 0 R)
    rcases ih (by simpa [Multiset.add_cons] using hp) with ⟨k, dk⟩
    exact tr (by simpa using hc) hr ⟨k + 1, .andL dk⟩
  | @orOut₁ _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hp := hf (.here (A := A₁) (.zero w)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.or A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, dk⟩; exact tr (by simpa using hc) hr ⟨k + 1, .orR₁ A₂ dk⟩
  | @orOut₂ _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hp := hf (.here (A := A₂) (.zero w)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.or A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, dk⟩; exact tr (by simpa using hc) hr ⟨k + 1, .orR₂ A₁ dk⟩
  | @orIn _ _ C A₁ A₂ _ _ ih₁ ih₂ =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, _⟩
    have p₁ := hf (.inp w A₁) (zero_rel_disj w 0 R); have p₂ := hf (.inp w A₂) (zero_rel_disj w 0 R)
    have hc := hf (.inp w (A₁.or A₂)) (zero_rel_disj w 0 R)
    rcases ih₁ (by simpa using p₁) with ⟨k₁, dk₁⟩; rcases ih₂ (by simpa using p₂) with ⟨k₂, dk₂⟩
    exact tr (by simpa using hc) hr ⟨max k₁ k₂ + 1, .orL dk₁ dk₂⟩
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
    rcases ih (by simpa using hp) with ⟨k, dk⟩
    exact tr (by simpa [Λc] using hc) hr ⟨k + 1, .diaL huL dk⟩
  | @impOut _ C A₁ A₂ _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have hp := hf (.here (A := A₂) (.inp w A₁)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.imp A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, dk⟩; exact tr (by simpa using hc) hr ⟨k + 1, .impR dk⟩
  | @serD _ C x hser _ ih =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, q, B, R, Γ, hT, hw, hf, _⟩
    let Λc : LSeq ℕ P α := ⟨R, Γ, q, B⟩
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset Λc.labels_finite.toFinset
    have huL : u ∉ Λc.labels := by simpa [Λc] using hu
    have huR : u ∉ insert 0 (labelsRel R) := hT.labels_eq ▸ huL
    have hp := hf (RelatesLHSTree.nest (z := u) (x := x) (fun e => huR (e ▸ hw)) (by simp)
      (.zero u)) (fresh_edge_disj huR)
    have hc := hf (.zero w) (zero_rel_disj w 0 R)
    rcases ih (by simpa using hp) with ⟨k, dk⟩
    exact tr (by simpa [Λc] using hc) hr ⟨k + 1, .serD hser huL dk⟩
  | @impIn _ _ C A₁ A₂ _ _ ih₁ ih₂ =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, _, _, R, _, _, _, hf, hp⟩
    have p₂ := hf (.inp w A₂) (zero_rel_disj w 0 R)
    have hc := hf (.inp w (A₁.imp A₂)) (zero_rel_disj w 0 R)
    rcases ih₁ (hp (A₁.imp A₂) A₁) with ⟨k₁, dk₁⟩; rcases ih₂ (by simpa using p₂) with ⟨k₂, dk₂⟩
    exact tr (by simpa using hc) hr ⟨max k₁ k₂ + 1, .impL dk₁ dk₂⟩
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
    rcases ih (by simpa using hp) with ⟨k, dk⟩
    exact tr (by simpa [Λc] using hc) hr
      ⟨k + 1, .boxR (fun m => huB (Set.mem_insert_of_mem _ m)) dk⟩
  | @andOut _ _ C A₁ A₂ _ _ ih₁ ih₂ =>
    intro r Λ hr; rcases C.exists_relatesNestedTree (0 : ℕ) with ⟨w, R, _, _, _, _, hf⟩
    have p₁ := hf (.here (A := A₁) (.zero w)) (zero_rel_disj w 0 R)
    have p₂ := hf (.here (A := A₂) (.zero w)) (zero_rel_disj w 0 R)
    have hc := hf (.here (A := A₁.and A₂) (.zero w)) (zero_rel_disj w 0 R)
    rcases ih₁ (by simpa using p₁) with ⟨k₁, dk₁⟩; rcases ih₂ (by simpa using p₂) with ⟨k₂, dk₂⟩
    exact tr (by simpa using hc) hr ⟨max k₁ k₂ + 1, .andR dk₁ dk₂⟩
  | @propDia _ _ _ _ _ _ _ _ _ _ hp₁ hp₂ hpath _ ih =>
    intro r Λ hr; rcases hp₁.exists_relatesNestedTree with ⟨R₁, Γ₁, hr₁, _, e₁, f₁⟩
    rcases hp₂.exists_relatesNestedTree with ⟨R₂, Γ₂, hr₂, _, e₂, f₂⟩
    have hReq := hr₁.isLabeledTreeSeq.relTree.eq_of_propGraph_edges
      hr₂.isLabeledTreeSeq.relTree (e₁.symm.trans e₂)
    subst hReq
    rcases rcalc_sub_ctx_unbounded (fun ⟨z, F⟩ m => (f₁ z F).mp ((f₂ z F).mpr m)) (ih hr₂) with
      ⟨k, dk⟩
    exact tr hr₁ hr ⟨k + 1, .propDia (hpath.of_edges_eq e₁) dk⟩
  | @propBox _ _ w u _ _ _ x A hAdd hw hpath _ ih =>
    intro r Λ hr₀'; rcases hAdd.exists_relatesNestedTree with ⟨R, Γ, q, C_out, hr, hr', _, e, f⟩
    have hwΓ : ⟨w, A.box x⟩ ∈ Γ := (f w (A.box x)).mp hw
    rcases ih hr' with ⟨k, dk⟩
    have dk' : RCalcDerivAt 𝒜 k ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ.erase ⟨w, A.box x⟩, q, C_out⟩ :=
      by rw [Multiset.cons_swap, Multiset.cons_erase hwΓ]; exact dk
    have dk'' := RCalcDerivAt.propBox (hpath.of_edges_eq e) dk'
    rw [Multiset.cons_erase hwΓ] at dk''; exact tr hr hr₀' ⟨k + 1, dk''⟩

/-- Every nested sequent derivation in $\mathbf{N}^*_\Sigma(\mathcal{A})$ transforms into a
derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ for any related labeled tree sequent. -/
theorem ncalcDerivAt_to_rcalcDeriv {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {r : L} {h : ℕ} {S : FullSeq P α} {Λ : LabeledSequent L P α}
    (hd : NCalcDerivAt 𝒜 h S) (hrel : RelatesNestedTree r S Λ) : RCalcDeriv 𝒜 Λ := by
  have hrel₀ := relatesNestedTree_toLabeledTree (0 : ℕ) S
  rcases ncalcDerivAt_to_rcalc_nat hd hrel₀ with ⟨k, dk⟩
  rcases hrel₀.exists_mapLabel hrel with ⟨f, _, rfl⟩
  exact ⟨k, rcalcDerivAt_mapLabel dk f⟩

/-- Deductive equivalence between $\mathbf{L}^*_\Sigma(\mathcal{A})$ on labeled tree sequents at
root $w$ and $\mathbf{N}^*_\Sigma(\mathcal{A})$ under $\mathfrak{N}_w$. -/
theorem rcalcDeriv_iff_ncalcDeriv_toNestedSeq {L P α : Type*} [Infinite L]
    {𝒜 : Set (AxiomSchema α)} {w : L} {Λ : LabeledSequent L P α} (hT : IsLabeledTreeSeq w Λ) :
    RCalcDeriv 𝒜 Λ ↔ NCalcDeriv 𝒜 (toNestedSeq w Λ) :=
  ⟨fun ⟨_, hd⟩ =>
    let ⟨h', _, dn⟩ := rcalcDerivAt_to_ncalcDerivLe hd (relatesNestedTree_toNestedSeq hT)
    ⟨h', dn⟩,
   fun ⟨_, hd⟩ => ncalcDerivAt_to_rcalcDeriv hd (relatesNestedTree_toNestedSeq hT)⟩

/-- Deductive equivalence between $\mathbf{N}^*_\Sigma(\mathcal{A})$ and
$\mathbf{L}^*_\Sigma(\mathcal{A})$ under $\mathfrak{L}_w$. -/
theorem ncalcDeriv_iff_rcalcDeriv_toLabeledTree {L P α : Type*} [Infinite L]
    {𝒜 : Set (AxiomSchema α)} (w : L) (S : FullSeq P α) :
    NCalcDeriv 𝒜 S ↔ RCalcDeriv 𝒜 (toLabeledTree w S) := by
  rw [rcalcDeriv_iff_ncalcDeriv_toNestedSeq (toLabeledTree_isLabeledTreeSeq w S),
    toNestedSeq_toLabeledTree]

/-- Formula derivability in $\mathbf{N}^*_\Sigma(\mathcal{A})$ is equivalent to derivability of
$\emptyset \vdash w : A$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem ncalcFormulaDeriv_iff_rcalcDeriv {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (w : L) (A : Formula P α) : NCalcFormulaDeriv 𝒜 A ↔ RCalcDeriv 𝒜 ⟨0, 0, w, A⟩ :=
  ⟨fun ⟨_, hd⟩ => ncalcDerivAt_to_rcalcDeriv hd (.here (.zero w)),
   fun ⟨_, hd⟩ => let ⟨h', _, dn⟩ := rcalcDerivAt_to_ncalcDerivLe hd (.here (.zero w)); ⟨h', dn⟩⟩

/-- Soundness and completeness of $\mathbf{N}^*_\Sigma(\mathcal{A})$ for
$(\Sigma, \mathcal{A})$-valid formulas. -/
theorem ncalcFormulaDeriv_iff_valid {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A : Formula P α} :
    NCalcFormulaDeriv 𝒜 A ↔ Valid 𝒜 A :=
  (ncalcFormulaDeriv_iff_rcalcDeriv (0 : ℕ) A).trans rcalc_empty_iff_valid

/-- Equivalence between formula derivability in $\mathbf{N}^*_\Sigma(\mathcal{A})$ and theoremhood
in $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$. -/
theorem ncalcFormulaDeriv_iff_ikmThm {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A : Formula P α} :
    NCalcFormulaDeriv 𝒜 A ↔ IKmThm 𝒜 A :=
  ncalcFormulaDeriv_iff_valid.trans ikmThm_iff_valid.symm

/-- Sequent-level soundness and completeness of $\mathbf{N}^*_\Sigma(\mathcal{A})$ via the
relational tree translation $\mathfrak{L}_w(\Sigma)$. -/
theorem ncalcDeriv_iff_sequentValid_toLabeledTree {L P α : Type*} [Infinite L]
    {𝒜 : Set (AxiomSchema α)} (w : L) (S : FullSeq P α) :
    NCalcDeriv 𝒜 S ↔ SequentValid 𝒜 (toLabeledTree w S) :=
  (ncalcDeriv_iff_rcalcDeriv_toLabeledTree w S).trans
    (rcalcDeriv_iff_sequentValid_of_isRelForest
      (toLabeledTree_isLabeledTreeSeq w S).relTree.isRelForest)

end Papers.arxiv_2210_17139
end
