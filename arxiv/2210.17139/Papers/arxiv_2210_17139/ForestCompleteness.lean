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

public import Papers.arxiv_2210_17139.StructuralRefinement

/-!
# Strong Sequent Completeness on Relational Forests

This module establishes strong sequent completeness of the labeled calculus
$\mathbf{L}_\Sigma(\mathcal{A})$ and the refined labeled calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$ for arbitrary labeled sequents whose relational atoms form a
relational forest (`IsRelForest Λ.rels`), formalizing the semantic-to-proof-theoretic bridge used
in Theorem 14 (`thm:proof-search`) of Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar
Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.lcalc_complete_of_isRelForest`: If `Λ.rels` is a relational forest and
  `SequentValid 𝒜 Λ`, then `Λ` is derivable in $\mathbf{L}_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.lcalcDeriv_iff_sequentValid_of_isRelForest`: Soundness and completeness
  equivalence `LCalcDeriv 𝒜 Λ ↔ SequentValid 𝒜 Λ` on relational forests.
* `Papers.arxiv_2210_17139.rcalc_complete_of_isRelForest`: If `Λ.rels` is a relational forest and
  `SequentValid 𝒜 Λ`, then `Λ` is derivable in $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.rcalcDeriv_iff_sequentValid_of_isRelForest`: Soundness and completeness
  equivalence `RCalcDeriv 𝒜 Λ ↔ SequentValid 𝒜 Λ` on relational forests.

## Source correspondence

* `thm:calc-complete` (`body-3.tex:671`), `thm:ikal-sound-complete` (`body-4.tex:373`),
  `thm:proof-search` (`app-decid-proof.tex:96`) -> `lcalc_complete_of_isRelForest`,
  `lcalcDeriv_iff_sequentValid_of_isRelForest`, `rcalc_complete_of_isRelForest`,
  `rcalcDeriv_iff_sequentValid_of_isRelForest`

## Formalization Notes

On cyclic relational multisets $\mathcal{R}$, sequent soundness fails for $(\supset_r)$ as shown by
`cyclic_sequent_counterexample` in `Papers.arxiv_2210_17139.LabeledSoundness` (see
`README.md#formalization-notes`). On relational forests (`IsRelForest Λ.rels`), soundness and
completeness hold with exact equivalence between `RCalcDeriv 𝒜 Λ` and `SequentValid 𝒜 Λ`.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

universe u v w

/-! ### Indexed Disjoint Union of Bi-Relational $(\Sigma, \mathcal{A})$-Models -/

private inductive DisjWorld.{u₀, w₁} {L : Type w₁}
    (W_fam : L → Type u₀) : Type (max u₀ w₁)
  | mk (z : L) (a : W_fam z) : DisjWorld W_fam

private inductive DisjLe {L : Type*} {W_fam : L → Type*}
    [∀ z, Preorder (W_fam z)] : DisjWorld W_fam → DisjWorld W_fam → Prop
  | mk (z : L) {a b : W_fam z} : a ≤ b → DisjLe (.mk z a) (.mk z b)

private local instance instPreorderDisjWorld {L : Type*} {W_fam : L → Type*}
    [∀ z, Preorder (W_fam z)] : Preorder (DisjWorld W_fam) where
  le := DisjLe
  le_refl x := by
    cases x with
    | mk z a => exact .mk z le_rfl
  le_trans x y q h₁ h₂ := by
    cases h₁ with
    | mk z hab =>
      cases h₂ with
      | mk _ hbc => exact .mk z (le_trans hab hbc)

private inductive DisjRel {L P α : Type*}
    {W_fam : L → Type*} [∀ z, Preorder (W_fam z)]
    (M_fam : ∀ z, BiRelModel (W_fam z) P α) (c : ModalChar α) :
    DisjWorld W_fam → DisjWorld W_fam → Prop
  | mk (z : L) {a b : W_fam z} :
      (M_fam z).rel c a b → DisjRel M_fam c (.mk z a) (.mk z b)

private def disjModel {L P α : Type*}
    {W_fam : L → Type*} [∀ z, Preorder (W_fam z)]
    (M_fam : ∀ z, BiRelModel (W_fam z) P α) (z₀ : L) :
    BiRelModel (DisjWorld W_fam) P α where
  nonempty := let ⟨a₀⟩ := (M_fam z₀).nonempty; ⟨DisjWorld.mk z₀ a₀⟩
  rel := DisjRel M_fam
  val x := match x with | .mk z a => (M_fam z).val a
  f1 c _ _ _ hrel hle := by
    cases hrel with
    | mk z hrel₀ =>
      cases hle with
      | mk _ hle₀ =>
        rcases (M_fam z).f1 c _ _ _ hrel₀ hle₀ with ⟨a', h₁, h₂⟩
        exact ⟨DisjWorld.mk z a', .mk z h₁, .mk z h₂⟩
  f2 c _ _ _ hle hrel := by
    cases hle with
    | mk z hle₀ =>
      cases hrel with
      | mk _ hrel₀ =>
        rcases (M_fam z).f2 c _ _ _ hle₀ hrel₀ with ⟨b', h₁, h₂⟩
        exact ⟨DisjWorld.mk z b', .mk z h₁, .mk z h₂⟩
  f3 c x y := by
    constructor
    · intro h
      cases h with
      | mk z h₀ => exact .mk z (((M_fam z).f3 c _ _).mp h₀)
    · intro h
      cases h with
      | mk z h₀ => exact .mk z (((M_fam z).f3 c _ _).mpr h₀)
  val_mono _ _ hle := by
    cases hle with
    | mk z hle₀ => exact (M_fam z).val_mono _ _ hle₀

private theorem disjModel_relStr {L P α : Type*}
    {W_fam : L → Type*} [∀ z, Preorder (W_fam z)]
    (M_fam : ∀ z, BiRelModel (W_fam z) P α) (z₀ : L) :
    ∀ (s : List (ModalChar α)) (x y : DisjWorld W_fam),
      (disjModel M_fam z₀).relStr s x y →
      ∃ (z : L) (a b : W_fam z),
        x = .mk z a ∧ y = .mk z b ∧ (M_fam z).relStr s a b := by
  intro s
  induction s with
  | nil =>
    rintro ⟨z, a⟩ _ rfl
    exact ⟨z, a, a, rfl, rfl, rfl⟩
  | cons c s ih =>
    rintro _ y ⟨m, hrel, hs⟩
    cases hrel with
    | mk z hrel₀ =>
      rcases ih (.mk z _) y hs with ⟨z', a', b', heq, rfl, hs₀⟩
      cases heq
      exact ⟨z, _, b', rfl, rfl, _, hrel₀, hs₀⟩

private theorem disjModel_isExtModel {L P α : Type*}
    {𝒜 : Set (AxiomSchema α)} {W_fam : L → Type*} [∀ z, Preorder (W_fam z)]
    {M_fam : ∀ z, BiRelModel (W_fam z) P α}
    (hExt : ∀ z, IsExtModel 𝒜 (M_fam z)) (z₀ : L) :
    IsExtModel 𝒜 (disjModel M_fam z₀) := by
  intro ax hax
  cases ax with
  | ser c =>
    rintro ⟨z, a⟩
    rcases hExt z (.ser c) hax a with ⟨b, hrel⟩
    exact ⟨.mk z b, .mk z hrel⟩
  | ipa s c =>
    intro x y hrelS
    rcases disjModel_relStr M_fam z₀ s x y hrelS with ⟨z, a, b, rfl, rfl, hs₀⟩
    exact .mk z (hExt z (.ipa s c) hax a b hs₀)

private theorem forces_disjModel_iff {L P α : Type*}
    {W_fam : L → Type*} [∀ z, Preorder (W_fam z)]
    (M_fam : ∀ z, BiRelModel (W_fam z) P α) (z₀ z : L) (a : W_fam z)
    (B : Formula P α) :
    Forces (disjModel M_fam z₀) (.mk z a) B ↔ Forces (M_fam z) a B := by
  induction B generalizing a with
  | atom _ => rfl
  | bot => rfl
  | or B₁ B₂ ih₁ ih₂ => exact or_congr (ih₁ a) (ih₂ a)
  | and B₁ B₂ ih₁ ih₂ => exact and_congr (ih₁ a) (ih₂ a)
  | imp B₁ B₂ ih₁ ih₂ =>
    constructor
    · intro h a' haa' hB₁
      exact (ih₂ a').mp (h (.mk z a') (.mk z haa') ((ih₁ a').mpr hB₁))
    · intro h x' hle hB₁
      cases hle with
      | mk _ haa' => exact (ih₂ _).mpr (h _ haa' ((ih₁ _).mp hB₁))
  | dia c B₁ ih =>
    constructor
    · rintro ⟨_, ⟨_, hrel⟩, hB₁⟩
      exact ⟨_, hrel, (ih _).mp hB₁⟩
    · rintro ⟨b, hrel, hB₁⟩
      exact ⟨.mk z b, .mk z hrel, (ih b).mpr hB₁⟩
  | box c B₁ ih =>
    constructor
    · intro h a' b' haa' hrel
      exact (ih b').mp (h (.mk z a') (.mk z b') (.mk z haa') (.mk z hrel))
    · intro h x' y' hle hrel
      cases hle with
      | mk _ haa' =>
        cases hrel with
        | mk _ hrel₀ => exact (ih _).mpr (h _ _ haa' hrel₀)

/-! ### Context Splitting and Finite Conjunction Derivation Helpers -/

private theorem lcalc_wk_full {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (R' : Multiset (RelAtom L α)) (Γ' : Multiset (LabeledFormula L P α))
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {z : L} {B : Formula P α} (hd : LCalcDeriv 𝒜 ⟨R, Γ, z, B⟩) :
    LCalcDeriv 𝒜 ⟨R' + R, Γ + Γ', z, B⟩ := by
  rcases hd with ⟨h, dh⟩
  rcases lcalc_wk_hp_admiss (R' := R') (Γ' := Γ') dh with ⟨k, _, dk⟩
  exact ⟨k, dk⟩

private theorem lcalc_listConj_from_ctx {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)) (z : L) :
    ∀ (fs : List (Formula P α)),
      (∀ B ∈ fs, LabeledFormula.mk z B ∈ Γ) →
      LCalcDeriv 𝒜 ⟨R, Γ, z, Formula.listConj fs⟩
  | [], _ => ⟨1, .impR (.botL R Γ z z .bot)⟩
  | B :: fs, hmem => by
    classical
    rcases Multiset.exists_cons_of_mem (hmem B List.mem_cons_self) with ⟨Γ', hΓ⟩
    have hdB : LCalcDeriv 𝒜 ⟨R, Γ, z, B⟩ := hΓ ▸ lcalc_gen_id 𝒜 B R Γ' z
    have hdfs : LCalcDeriv 𝒜 ⟨R, Γ, z, Formula.listConj fs⟩ :=
      lcalc_listConj_from_ctx R Γ z fs fun D hD => hmem D (List.mem_cons_of_mem B hD)
    rcases hdB with ⟨k₁, d₁⟩
    rcases hdfs with ⟨k₂, d₂⟩
    exact ⟨max k₁ k₂ + 1, .andR d₁ d₂⟩

private theorem lcalc_unpack_listConj {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (R : Multiset (RelAtom L α)) (u₁ v₀ : L) (B : Formula P α) :
    ∀ (l_u : List (LabeledFormula L P α)) (Δ : Multiset (LabeledFormula L P α)),
      (∀ lf ∈ l_u, lf.label = u₁) →
      LCalcDeriv 𝒜 ⟨R, ⟨u₁, Formula.listConj (l_u.map LabeledFormula.form)⟩ ::ₘ Δ, v₀, B⟩ →
      LCalcDeriv 𝒜 ⟨R, (l_u : Multiset (LabeledFormula L P α)) + Δ, v₀, B⟩
  | [], Δ, _, hd => by
    have htop : LCalcDeriv 𝒜 ⟨R, Δ, u₁, Formula.top⟩ := ⟨1, .impR (.botL R Δ u₁ u₁ .bot)⟩
    simpa using lcalc_cut_same htop hd
  | ⟨z, D⟩ :: l_u, Δ, hlbl, hd => by
    have hz : u₁ = z := (hlbl ⟨z, D⟩ List.mem_cons_self).symm
    subst z
    rcases hd with ⟨h, dh⟩
    rcases lcalc_andL_hp_invert dh with ⟨k, _, dk⟩
    rw [Multiset.cons_swap] at dk
    have ih := lcalc_unpack_listConj R u₁ v₀ B l_u (⟨u₁, D⟩ ::ₘ Δ)
      (fun lf hlf => hlbl lf (List.mem_cons_of_mem _ hlf)) ⟨k, dk⟩
    change LCalcDeriv 𝒜 ⟨R, (⟨u₁, D⟩ ::ₘ (l_u : Multiset (LabeledFormula L P α))) + Δ, v₀, B⟩
    simpa only [Multiset.cons_add, Multiset.add_cons] using ih

/-! ### Base Case (`R = 0`) and Inductive Leaf-Folding Step -/

private theorem not_valid_imp_witness {P : Type u} {α : Type v}
    {𝒜 : Set (AxiomSchema α)} {B D : Formula P α} (h : ¬ Valid 𝒜 (B.imp D)) :
    ∃ (W : Type (max u v)) (_ : Preorder W) (M : BiRelModel W P α),
      IsExtModel 𝒜 M ∧ ∃ a : W, Forces M a B ∧ ¬ Forces M a D := by
  classical
  by_contra hno
  apply h
  intro W _ M hM a₀ a₁ _ hB
  by_contra hD
  exact hno ⟨W, inferInstance, M, hM, a₁, hB, hD⟩

private theorem lcalc_complete_zero_rels {L : Type w} {P : Type u} {α : Type v}
    [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (Γ : Multiset (LabeledFormula L P α)) (v₀ : L) (A : Formula P α)
    (hval : SequentValid 𝒜 ⟨0, Γ, v₀, A⟩) :
    LCalcDeriv 𝒜 ⟨0, Γ, v₀, A⟩ := by
  classical
  rcases Quotient.exists_rep Γ with ⟨lΓ, rfl⟩
  let formsAt : L → List (Formula P α) := fun z =>
    (lΓ.filter fun lf => decide (lf.label = z)).map LabeledFormula.form
  let C : L → Formula P α := fun z => Formula.listConj (formsAt z)
  have hmem_formsAt : ∀ (z : L) (B : Formula P α),
      B ∈ formsAt z ↔ LabeledFormula.mk z B ∈ (lΓ : Multiset (LabeledFormula L P α)) := by
    intro z B
    simp only [formsAt, List.mem_map, List.mem_filter, decide_eq_true_eq, Multiset.mem_coe]
    constructor
    · rintro ⟨⟨z', B'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    · intro hmem; exact ⟨⟨z, B⟩, ⟨hmem, rfl⟩, rfl⟩
  by_cases hv₀ : Valid 𝒜 ((C v₀).imp A)
  · have hd₁ : LCalcDeriv 𝒜 ⟨0, (lΓ : Multiset _), v₀, (C v₀).imp A⟩ := by
      simpa using lcalc_wk_full 0 (lΓ : Multiset _) (lcalc_complete hv₀ v₀)
    have hdC : LCalcDeriv 𝒜
        ⟨0, ⟨v₀, (C v₀).imp A⟩ ::ₘ (lΓ : Multiset _), v₀, C v₀⟩ :=
      lcalc_listConj_from_ctx 0 _ v₀ (formsAt v₀) fun B hB =>
        Multiset.mem_cons_of_mem ((hmem_formsAt v₀ B).mp hB)
    have hdA : LCalcDeriv 𝒜 ⟨0, ⟨v₀, A⟩ ::ₘ (lΓ : Multiset _), v₀, A⟩ :=
      lcalc_gen_id 𝒜 A 0 _ v₀
    rcases hdC with ⟨k₁, d₁⟩
    rcases hdA with ⟨k₂, d₂⟩
    exact lcalc_cut_same hd₁ ⟨max k₁ k₂ + 1, .impL d₁ d₂⟩
  · by_cases hbot : ∃ z : L, z ≠ v₀ ∧ Valid 𝒜 ((C z).imp .bot)
    · rcases hbot with ⟨z, _, hzValid⟩
      have hd₁ : LCalcDeriv 𝒜 ⟨0, (lΓ : Multiset _), z, (C z).imp .bot⟩ := by
        simpa using lcalc_wk_full 0 (lΓ : Multiset _) (lcalc_complete hzValid z)
      have hdC : LCalcDeriv 𝒜
          ⟨0, ⟨z, (C z).imp .bot⟩ ::ₘ (lΓ : Multiset _), z, C z⟩ :=
        lcalc_listConj_from_ctx 0 _ z (formsAt z) fun B hB =>
          Multiset.mem_cons_of_mem ((hmem_formsAt z B).mp hB)
      rcases hdC with ⟨k₁, d₁⟩
      have hd₂ : LCalcDeriv 𝒜 ⟨0, ⟨z, (C z).imp .bot⟩ ::ₘ (lΓ : Multiset _), v₀, A⟩ :=
        ⟨max k₁ 0 + 1, .impL d₁ (.botL 0 _ z v₀ A)⟩
      exact lcalc_cut_same hd₁ hd₂
    · exfalso
      have hwit : ∀ z : L, ∃ (W : Type (max u v)) (_ : Preorder W) (M : BiRelModel W P α),
          IsExtModel 𝒜 M ∧ ∃ a : W, Forces M a (C z) ∧ (z = v₀ → ¬ Forces M a A) := by
        intro z
        by_cases hz : z = v₀
        · subst hz
          rcases not_valid_imp_witness hv₀ with ⟨W, instW, M, hM, a, hC, hnA⟩
          exact ⟨W, instW, M, hM, a, hC, fun _ => hnA⟩
        · have hnz : ¬ Valid 𝒜 ((C z).imp .bot) := fun h => hbot ⟨z, hz, h⟩
          rcases not_valid_imp_witness hnz with ⟨W, instW, M, hM, a, hC, _⟩
          exact ⟨W, instW, M, hM, a, hC, fun heq => False.elim (hz heq)⟩
      let W_fam : L → Type (max u v) := fun z => (hwit z).choose
      let inst_fam : ∀ z, Preorder (W_fam z) := fun z => (hwit z).choose_spec.choose
      let M_fam : ∀ z, BiRelModel (W_fam z) P α :=
        fun z => (hwit z).choose_spec.choose_spec.choose
      have hExt : ∀ z, IsExtModel 𝒜 (M_fam z) :=
        fun z => (hwit z).choose_spec.choose_spec.choose_spec.1
      let a_fam : ∀ z, W_fam z :=
        fun z => (hwit z).choose_spec.choose_spec.choose_spec.2.choose
      have ha_spec : ∀ z, Forces (M_fam z) (a_fam z) (C z) ∧
          (z = v₀ → ¬ Forces (M_fam z) (a_fam z) A) :=
        fun z => (hwit z).choose_spec.choose_spec.choose_spec.2.choose_spec
      let M_disj := disjModel M_fam v₀
      let I_disj : L → DisjWorld W_fam := fun z => .mk z (a_fam z)
      have hR : RelsSat M_disj I_disj 0 := fun _ hr => nomatch hr
      have hΓ : CtxSat M_disj I_disj (lΓ : Multiset _) := by
        intro lf hlf
        have hCz := (forces_listConj_iff (formsAt lf.label)).mp (ha_spec lf.label).1
        have hB := hCz lf.form ((hmem_formsAt lf.label lf.form).mpr hlf)
        exact (forces_disjModel_iff M_fam v₀ lf.label (a_fam lf.label) lf.form).mpr hB
      have hA_disj := hval (DisjWorld W_fam) M_disj
        (disjModel_isExtModel hExt v₀) I_disj hR hΓ
      exact (ha_spec v₀).2 rfl
        ((forces_disjModel_iff M_fam v₀ v₀ (a_fam v₀) A).mp hA_disj)

private theorem lcalc_complete_add_leaf_tgt {L : Type w} {P : Type u} {α : Type v}
    [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} (hF : IsRelForest R)
    (ih : ∀ (Γ' : Multiset (LabeledFormula L P α)) (v' : L) (B' : Formula P α),
      SequentValid 𝒜 ⟨R, Γ', v', B'⟩ → LCalcDeriv 𝒜 ⟨R, Γ', v', B'⟩)
    {w₁ u₁ : L} {x : ModalChar α} (hu₁ : u₁ ∉ labelsRel R) (hwu₁ : w₁ ≠ u₁)
    (Γ : Multiset (LabeledFormula L P α)) (v₀ : L) (A : Formula P α)
    (hval : SequentValid 𝒜 ⟨⟨w₁, x, u₁⟩ ::ₘ R, Γ, v₀, A⟩) :
    LCalcDeriv 𝒜 ⟨⟨w₁, x, u₁⟩ ::ₘ R, Γ, v₀, A⟩ := by
  classical
  let Γ_u := Γ.filter fun lf => lf.label = u₁
  let Γ_rest := Γ.filter fun lf => lf.label ≠ u₁
  have hΓ_split : Γ_u + Γ_rest = Γ := Multiset.filter_add_not (fun lf => lf.label = u₁) Γ
  rcases Quotient.exists_rep Γ_u with ⟨l_u, hl_u_quot⟩
  have hl_u : (l_u : Multiset (LabeledFormula L P α)) = Γ_u := hl_u_quot
  have hlu_lbl : ∀ lf ∈ l_u, lf.label = u₁ := by
    intro lf hlf
    have hmem : lf ∈ Γ_u := hl_u ▸ Multiset.mem_coe.mpr hlf
    exact (Multiset.mem_filter.mp hmem).2
  have hu₁_not_rest : u₁ ∉ labelsCtx Γ_rest := by
    rintro ⟨lf, hlf, rfl⟩
    exact (Multiset.mem_filter.mp hlf).2 rfl
  let C_u : Formula P α := Formula.listConj (l_u.map LabeledFormula.form)
  have hCtx_iff : ∀ {W : Type (max u (max v w))} [Preorder W] (M : BiRelModel W P α)
      (J : L → W), Forces M (J u₁) C_u → CtxSat M J Γ_rest → CtxSat M J Γ := by
    intro W _ M J hCu hrest lf hlf
    rw [← hΓ_split, Multiset.mem_add] at hlf
    rcases hlf with h₁ | h₂
    · rw [← hl_u, Multiset.mem_coe] at h₁
      have hlbl := hlu_lbl lf h₁
      have hCu' := (forces_listConj_iff _).mp hCu lf.form (List.mem_map_of_mem h₁)
      simpa [hlbl] using hCu'
    · exact hrest lf h₂
  have hR_upd : ∀ {W : Type (max u (max v w))} [Preorder W] (M : BiRelModel W P α)
      (J : L → W) (b : W),
      M.rel x (J w₁) b → RelsSat M J R →
      RelsSat M (Function.update J u₁ b) (⟨w₁, x, u₁⟩ ::ₘ R) := by
    intro W _ M J b hrel hR r hr
    rcases Multiset.mem_cons.mp hr with rfl | hrR
    · simpa [Function.update_of_ne hwu₁] using hrel
    · have hsrc : r.src ≠ u₁ := fun h => hu₁ ⟨r, hrR, Or.inl h.symm⟩
      have htgt : r.tgt ≠ u₁ := fun h => hu₁ ⟨r, hrR, Or.inr h.symm⟩
      simpa [Function.update_of_ne hsrc, Function.update_of_ne htgt] using hR r hrR
  by_cases huv : u₁ = v₀
  · subst huv
    have hval' : SequentValid 𝒜 ⟨R, Γ_rest, w₁, (C_u.imp A).box x⟩ := by
      intro W _ M hM I hR hrest w' u' hww' hrel' u'' huu'' hCu
      rcases M.f1 x w' u' u'' hrel' huu'' with ⟨w'', hw'w'', hrel''⟩
      rcases relsSat_lift_of_isRelForest hF I hR w₁ w'' (le_trans hww' hw'w'') with
        ⟨I₁, hI₁w, hI₁le, hI₁R⟩
      let I' : L → W := Function.update I₁ u₁ u''
      have hR' : RelsSat M I' (⟨w₁, x, u₁⟩ ::ₘ R) :=
        hR_upd M I₁ u'' (hI₁w.symm ▸ hrel'') hI₁R
      have hrest' : CtxSat M I' Γ_rest := by
        intro lf hlf
        have hne : lf.label ≠ u₁ := fun h => hu₁_not_rest ⟨lf, hlf, h.symm⟩
        simpa [I', Function.update_of_ne hne] using
          forces_persistence (hI₁le lf.label) (hrest lf hlf)
      have hΓ' : CtxSat M I' Γ := hCtx_iff M I' (by simpa [I'] using hCu) hrest'
      simpa [I'] using hval W M hM I' hR' hΓ'
    have hd_prev : LCalcDeriv 𝒜 ⟨R, Γ_rest, w₁, (C_u.imp A).box x⟩ := ih _ _ _ hval'
    have hd₁ : LCalcDeriv 𝒜
        ⟨⟨w₁, x, u₁⟩ ::ₘ R, ⟨u₁, C_u⟩ ::ₘ Γ_rest, w₁, (C_u.imp A).box x⟩ := by
      have hw := lcalc_wk_full {⟨w₁, x, u₁⟩} {⟨u₁, C_u⟩} hd_prev
      rw [Multiset.singleton_add, add_comm Γ_rest, Multiset.singleton_add] at hw
      exact hw
    have hd₂ : LCalcDeriv 𝒜
        ⟨⟨w₁, x, u₁⟩ ::ₘ R,
          ⟨w₁, (C_u.imp A).box x⟩ ::ₘ ⟨u₁, C_u⟩ ::ₘ Γ_rest, u₁, A⟩ := by
      let f₁ : LabeledFormula L P α := ⟨u₁, C_u.imp A⟩
      let f₂ : LabeledFormula L P α := ⟨w₁, (C_u.imp A).box x⟩
      let f₃ : LabeledFormula L P α := ⟨u₁, C_u⟩
      have hidCu : LCalcDeriv 𝒜
          ⟨⟨w₁, x, u₁⟩ ::ₘ R, f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Γ_rest, u₁, C_u⟩ := by
        rw [Multiset.cons_swap f₂ f₃, Multiset.cons_swap f₁ f₃]
        exact lcalc_gen_id 𝒜 C_u _ _ u₁
      have hidA : LCalcDeriv 𝒜
          ⟨⟨w₁, x, u₁⟩ ::ₘ R, ⟨u₁, A⟩ ::ₘ f₂ ::ₘ f₃ ::ₘ Γ_rest, u₁, A⟩ :=
        lcalc_gen_id 𝒜 A _ _ u₁
      rcases hidCu with ⟨k₁, d₁⟩
      rcases hidA with ⟨k₂, d₂⟩
      have dimp : LCalcDerivAt 𝒜 (max k₁ k₂ + 1)
          ⟨⟨w₁, x, u₁⟩ ::ₘ R, f₂ ::ₘ f₁ ::ₘ f₃ ::ₘ Γ_rest, u₁, A⟩ := by
        rw [Multiset.cons_swap]
        exact .impL d₁ d₂
      exact ⟨max k₁ k₂ + 2, .boxL dimp⟩
    have hcut := lcalc_cut_same hd₁ hd₂
    have hunpack := lcalc_unpack_listConj (⟨w₁, x, u₁⟩ ::ₘ R) u₁ u₁ A l_u Γ_rest hlu_lbl hcut
    simpa only [hl_u, hΓ_split] using hunpack
  · have hval' : SequentValid 𝒜 ⟨R, ⟨w₁, C_u.dia x⟩ ::ₘ Γ_rest, v₀, A⟩ := by
      intro W _ M hM I hR hctx
      rcases hctx ⟨w₁, C_u.dia x⟩ (Multiset.mem_cons_self _ _) with ⟨b, hrel, hCu⟩
      let I' : L → W := Function.update I u₁ b
      have hR' : RelsSat M I' (⟨w₁, x, u₁⟩ ::ₘ R) := hR_upd M I b hrel hR
      have hrest' : CtxSat M I' Γ_rest := by
        intro lf hlf
        have hne : lf.label ≠ u₁ := fun h => hu₁_not_rest ⟨lf, hlf, h.symm⟩
        simpa [I', Function.update_of_ne hne] using hctx lf (Multiset.mem_cons_of_mem hlf)
      have hΓ' : CtxSat M I' Γ := hCtx_iff M I' (by simpa [I'] using hCu) hrest'
      have hv₀_ne : v₀ ≠ u₁ := fun h => huv h.symm
      simpa [I', Function.update_of_ne hv₀_ne] using hval W M hM I' hR' hΓ'
    rcases ih _ _ _ hval' with ⟨h, dh⟩
    have hfresh : u₁ ∉ (LabeledSequent.mk R (⟨w₁, C_u.dia x⟩ ::ₘ Γ_rest) v₀ A).labels := by
      rintro ((hr | ⟨lf, hlf, rfl⟩) | hc)
      · exact hu₁ hr
      · rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact hwu₁.symm rfl
        · exact hu₁_not_rest ⟨lf, hlf', rfl⟩
      · exact huv (Set.mem_singleton_iff.mp hc)
    rcases lcalc_diaL_hp_invert hfresh dh with ⟨k, _, dk⟩
    have hunpack := lcalc_unpack_listConj (⟨w₁, x, u₁⟩ ::ₘ R) u₁ v₀ A l_u Γ_rest hlu_lbl ⟨k, dk⟩
    simpa only [hl_u, hΓ_split] using hunpack

/-! ### Main Completeness and Equivalence Theorems on Relational Forests -/

/-- Strong sequent completeness of $\mathbf{L}_\Sigma(\mathcal{A})$ on relational forests: if
`IsRelForest Λ.rels` and `SequentValid 𝒜 Λ`, then `LCalcDeriv 𝒜 Λ`. -/
theorem lcalc_complete_of_isRelForest {L : Type w} {P : Type u} {α : Type v}
    [Infinite L] {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α}
    (hF : IsRelForest Λ.rels) (hval : SequentValid 𝒜 Λ) :
    LCalcDeriv 𝒜 Λ := by
  rcases Λ with ⟨R, Γ, v₀, A⟩
  dsimp only at hF
  induction hF generalizing Γ v₀ A with
  | empty => exact lcalc_complete_zero_rels Γ v₀ A hval
  | add_leaf_tgt hF' hu₁ hwu₁ ih =>
    exact lcalc_complete_add_leaf_tgt hF' (fun Γ' v' B' hv => ih Γ' v' B' hv)
      hu₁ hwu₁ Γ v₀ A hval
  | @add_leaf_src R₀ w₁ u₁ x hF' hw₁ hwu₁ ih =>
    have hval_conv : SequentValid 𝒜 ⟨⟨u₁, x.conv, w₁⟩ ::ₘ R₀, Γ, v₀, A⟩ := by
      intro W _ M hM I hR hΓ
      refine hval W M hM I (fun r hr => ?_) hΓ
      rcases Multiset.mem_cons.mp hr with rfl | hr₀
      · exact (M.f3 x (I w₁) (I u₁)).mpr (hR ⟨u₁, x.conv, w₁⟩ (Multiset.mem_cons_self _ _))
      · exact hR r (Multiset.mem_cons_of_mem hr₀)
    have hd_conv := lcalc_complete_add_leaf_tgt hF' (fun Γ' v' B' hv => ih Γ' v' B' hv)
      hw₁ hwu₁.symm Γ v₀ A hval_conv
    have hwk : LCalcDeriv 𝒜 ⟨⟨u₁, x.conv, w₁⟩ ::ₘ ⟨w₁, x, u₁⟩ ::ₘ R₀, Γ, v₀, A⟩ := by
      have hw := lcalc_wk_full {⟨w₁, x, u₁⟩} 0 hd_conv
      simpa only [Multiset.singleton_add, add_zero, Multiset.cons_swap] using hw
    rcases hwk with ⟨k, dk⟩
    exact ⟨k + 1, .convR dk⟩
  | @dup R₀ r₀ hr₀ _ ih =>
    have hval' : SequentValid 𝒜 ⟨R₀, Γ, v₀, A⟩ := by
      intro W _ M hM I hR hΓ
      refine hval W M hM I (fun r hr => ?_) hΓ
      rcases Multiset.mem_cons.mp hr with heq | hr'
      · exact heq ▸ hR r₀ hr₀
      · exact hR r hr'
    have hwk := lcalc_wk_full {r₀} 0 (ih Γ v₀ A hval')
    simpa only [Multiset.singleton_add, add_zero] using hwk
  | @conv_dup R₀ r₀ hr₀ _ ih =>
    have hval' : SequentValid 𝒜 ⟨R₀, Γ, v₀, A⟩ := by
      intro W _ M hM I hR hΓ
      refine hval W M hM I (fun r hr => ?_) hΓ
      rcases Multiset.mem_cons.mp hr with heq | hr'
      · exact heq ▸ (M.f3 r₀.char (I r₀.src) (I r₀.tgt)).mp (hR r₀ hr₀)
      · exact hR r hr'
    have hwk := lcalc_wk_full {r₀.conv} 0 (ih Γ v₀ A hval')
    simpa only [Multiset.singleton_add, add_zero] using hwk

/-- Soundness and completeness of $\mathbf{L}_\Sigma(\mathcal{A})$ for arbitrary labeled sequents
whose relational atoms form a relational forest (`IsRelForest Λ.rels`). -/
theorem lcalcDeriv_iff_sequentValid_of_isRelForest {L : Type w} {P : Type u} {α : Type v}
    [Infinite L] {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α}
    (hF : IsRelForest Λ.rels) :
    LCalcDeriv 𝒜 Λ ↔ SequentValid 𝒜 Λ :=
  ⟨lcalcDeriv_sound_of_isRelForest hF, lcalc_complete_of_isRelForest hF⟩

/-- Strong sequent completeness of the refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$
on relational forests: if `IsRelForest Λ.rels` and `SequentValid 𝒜 Λ`, then `RCalcDeriv 𝒜 Λ`. -/
theorem rcalc_complete_of_isRelForest {L : Type w} {P : Type u} {α : Type v}
    [Infinite L] {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α}
    (hF : IsRelForest Λ.rels) (hval : SequentValid 𝒜 Λ) :
    RCalcDeriv 𝒜 Λ :=
  rcalc_of_lcalc (lcalc_complete_of_isRelForest hF hval)

/-- Soundness and completeness of the refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$
for arbitrary labeled sequents whose relational atoms form a relational forest
(`IsRelForest Λ.rels`). -/
theorem rcalcDeriv_iff_sequentValid_of_isRelForest {L : Type w} {P : Type u} {α : Type v}
    [Infinite L] {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α}
    (hF : IsRelForest Λ.rels) :
    RCalcDeriv 𝒜 Λ ↔ SequentValid 𝒜 Λ :=
  ⟨rcalcDeriv_sound_of_isRelForest hF, rcalc_complete_of_isRelForest hF⟩

end Papers.arxiv_2210_17139
