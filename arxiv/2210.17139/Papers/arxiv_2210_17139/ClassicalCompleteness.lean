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

public import Papers.arxiv_2210_17139.ClassicalGrammar
import Mathlib.Order.Zorn

/-!
# Cut Admissibility and Completeness for Classical Grammar Logics

Disconnected relational pruning, syntactic cut admissibility, and completeness of
$\mathsf{K_m}(\Sigma, \mathcal{A})$ and $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ from Section 6.2
of Tim S. Lyon (`arXiv:2210.17139v1`), under standard Lean axioms.

## Source correspondence
* Grammar correspondence (`body-6.tex:139-148`) -> `classicalGrammar`, `classicalGrammar_eq_grammar`
* `fig:classical-calculus` (`body-6.tex:144-223`) -> `ccalc_prune_disconnected`, `ccalc_cut`,
  `ccalc_ctrForm`, `ccalcDeriv_of_kmThm`, `kmThm_of_classicalValid`, `kmThm_iff_classicalValid`,
  `kmThm_iff_ccalcDeriv`
-/

public section
namespace Papers.arxiv_2210_17139
universe u v

/-- Classical $\mathcal{A}$-grammar collecting $(x \to s)$ and $(\overline{x} \to \overline{s})$. -/
def classicalGrammar {α : Type*} (𝒜 : Set (AxiomSchema α)) : Set (ProdRule α) :=
  {p | ∃ s x, AxiomSchema.ipa s x ∈ 𝒜 ∧ (p = (x, s) ∨ p = (x.conv, strConv s))}

/-- Explicit definition of `classicalGrammar`. -/
theorem classicalGrammar_def {α : Type*} (𝒜 : Set (AxiomSchema α)) : classicalGrammar 𝒜 =
    {p | ∃ s x, AxiomSchema.ipa s x ∈ 𝒜 ∧ (p = (x, s) ∨ p = (x.conv, strConv s))} := by rfl

/-- Membership characterization for `classicalGrammar`. -/
theorem mem_classicalGrammar_iff {α : Type*} {𝒜 : Set (AxiomSchema α)} {p : ProdRule α} :
    p ∈ classicalGrammar 𝒜 ↔
      ∃ s x, AxiomSchema.ipa s x ∈ 𝒜 ∧ (p = (x, s) ∨ p = (x.conv, strConv s)) := by rfl

/-- Corresponding intuitionistic and classical grammar logics share $g(\mathcal{A})$. -/
@[simp] theorem classicalGrammar_eq_grammar {α : Type*} (𝒜 : Set (AxiomSchema α)) :
    classicalGrammar 𝒜 = grammar 𝒜 := by
  ext ⟨x, s⟩; simp only [mem_classicalGrammar_iff, mem_grammar_iff, Prod.mk.injEq]
  refine ⟨fun ⟨_, _, hax, h⟩ => ?_, fun h => h.elim (fun hax => ⟨s, x, hax, Or.inl ⟨rfl, rfl⟩⟩)
    fun hax => ⟨strConv s, x.conv, hax, Or.inr ⟨by simp, by simp⟩⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · exact Or.inl hax
  rw [strConv_strConv, ModalChar.conv_conv]; exact Or.inr hax
private abbrev RSet (L α : Type*) := Multiset (RelAtom L α)
private abbrev CCtx (L P α : Type*) := Multiset (ClassicalLabeledFormula L P α)
private abbrev CF := ClassicalFormula
section SequentHelpers
variable {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
@[simp] private theorem cneg_posAtom (p : P) : (.posAtom p : CF P α).neg = .negAtom p := rfl
@[simp] private theorem cneg_negAtom (p : P) : (.negAtom p : CF P α).neg = .posAtom p := rfl
@[simp] private theorem cneg_or (A B : CF P α) : (A.or B).neg = A.neg.and B.neg := rfl
@[simp] private theorem cneg_and (A B : CF P α) : (A.and B).neg = A.neg.or B.neg := rfl
@[simp] private theorem cneg_dia (x : ModalChar α) (A : CF P α) : (A.dia x).neg = A.neg.box x := rfl
@[simp] private theorem cneg_box (x : ModalChar α) (A : CF P α) : (A.box x).neg = A.neg.dia x := rfl
private theorem cimp_eq (A B : CF P α) : A.imp B = A.neg.or B := rfl
private theorem mem_lCtx {z : L} {Γ : CCtx L P α} :
    z ∈ labelsClassicalCtx Γ ↔ ∃ lf ∈ Γ, z = lf.label := Iff.rfl
@[simp] private theorem relMap_mk (f : L → L) (w : L) (x : ModalChar α) (u : L) :
    RelAtom.mapLabel f ⟨w, x, u⟩ = ⟨f w, x, f u⟩ := rfl
@[simp] private theorem clfMap_mk (f : L → L) (w : L) (A : CF P α) :
    ClassicalLabeledFormula.mapLabel f ⟨w, A⟩ = ⟨f w, A⟩ := rfl
/-- The empty classical context has no labels. -/
@[simp] theorem labelsClassicalCtx_zero :
    labelsClassicalCtx (0 : Multiset (ClassicalLabeledFormula L P α)) = ∅ := by
  ext z; simp [mem_lCtx]
/-- Labels of a cons classical context. -/
@[simp] theorem labelsClassicalCtx_cons (lf : ClassicalLabeledFormula L P α)
    (Γ : Multiset (ClassicalLabeledFormula L P α)) :
    labelsClassicalCtx (lf ::ₘ Γ) = insert lf.label (labelsClassicalCtx Γ) := by
  ext z; simp [mem_lCtx]
@[simp] private theorem labelsClassicalCtx_add (Γ₁ Γ₂ : CCtx L P α) :
    labelsClassicalCtx (Γ₁ + Γ₂) = labelsClassicalCtx Γ₁ ∪ labelsClassicalCtx Γ₂ := by
  ext z; simp [mem_lCtx, or_and_right, exists_or]
@[simp] private theorem cseq_labels_eq (R : RSet L α) (Γ : CCtx L P α) :
    (ClassicalSequent.mk R Γ).labels = labelsRel R ∪ labelsClassicalCtx Γ := rfl
private theorem ccalcAt_perm {h : ℕ} {R : RSet L α} {Γ₁ Γ₂ : CCtx L P α}
    (hd : CCalcDerivAt 𝒜 h ⟨R, Γ₁⟩)
    (heq : Γ₁ = Γ₂ := by simp only [← Multiset.singleton_add]; ac_rfl) :
    CCalcDerivAt 𝒜 h ⟨R, Γ₂⟩ := heq ▸ hd
private theorem multiset_cons_eq_cons {β : Type*} {a b : β} {s t : Multiset β}
    (h : a ::ₘ s = b ::ₘ t) : (a = b ∧ s = t) ∨ ∃ u, a ≠ b ∧ s = b ::ₘ u ∧ t = a ::ₘ u := by
  classical
  by_cases hab : a = b; · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  rcases Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp
    (h ▸ Multiset.mem_cons_self b t)).resolve_left (Ne.symm hab)) with ⟨u, rfl⟩
  rw [Multiset.cons_swap a b u] at h
  exact Or.inr ⟨u, hab, rfl, ((Multiset.cons_inj_right b).mp h).symm⟩
private theorem propPath_prune_disconnected {R_keep R_drop : RSet L α}
    (hdisj : Disjoint (labelsRel R_keep) (labelsRel R_drop)) {w u : L} (hw : w ∉ labelsRel R_drop)
    (π : PropPath L α w u) (hIn : π.InGraph (propGraph (R_keep + R_drop))) :
    π.InGraph (propGraph R_keep) ∧ u ∉ labelsRel R_drop := by
  induction π with
  | emp _ => exact ⟨trivial, hw⟩
  | @step _ v _ _ _ ih =>
    rcases hIn with ⟨he, hIn'⟩; rw [propGraph_add] at he; rcases he with heKeep | heDrop
    · have hvK : v ∈ labelsRel R_keep := heKeep.elim fun r ⟨hr, h⟩ => h.elim
        (fun h1 => (Prod.mk.inj (Prod.mk.inj h1).2).2 ▸ ⟨r, hr, Or.inr rfl⟩)
        (fun h2 => (Prod.mk.inj (Prod.mk.inj h2).2).2 ▸ ⟨r, hr, Or.inl rfl⟩)
      have ⟨h1, h2⟩ := ih (Set.disjoint_left.mp hdisj hvK) hIn'; exact ⟨⟨heKeep, h1⟩, h2⟩
    · exact False.elim (heDrop.elim fun r ⟨hr, h⟩ => h.elim
        (fun h1 => hw ((Prod.mk.inj h1).1 ▸ ⟨r, hr, Or.inl rfl⟩))
        (fun h2 => hw ((Prod.mk.inj h2).1 ▸ ⟨r, hr, Or.inr rfl⟩)))

/-- Disjoint relational multisets can be pruned height-preservingly in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalc_prune_disconnected {h : ℕ} {R_keep R_drop : Multiset (RelAtom L α)}
    {Γ : Multiset (ClassicalLabeledFormula L P α)}
    (hdisj : Disjoint (ClassicalSequent.mk R_keep Γ).labels (labelsRel R_drop))
    (hd : CCalcDerivAt 𝒜 h ⟨R_keep + R_drop, Γ⟩) : CCalcDerivLe 𝒜 h ⟨R_keep, Γ⟩ := by
  suffices aux : ∀ {h : ℕ} {Λ : ClassicalSequent L P α}, CCalcDerivAt 𝒜 h Λ → ∀ R₁ R₂,
      Λ.rels = R₁ + R₂ → Disjoint (ClassicalSequent.mk R₁ Λ.ctx).labels (labelsRel R₂) →
      CCalcDerivLe 𝒜 h ⟨R₁, Λ.ctx⟩ from aux hd R_keep R_drop rfl hdisj
  intro h Λ hd; induction hd with
  | id _ Γ₀ w p => intro R₁ _ _ _; exact ⟨0, Nat.zero_le _, .id R₁ Γ₀ w p⟩
  | orR _ ih =>
    rintro R₁ R₂ rfl hdisj; rcases ih R₁ R₂ rfl (by simp_all) with ⟨h', hh', d'⟩
    exact ⟨h' + 1, Nat.succ_le_succ hh', .orR d'⟩
  | andR _ _ ih₁ ih₂ =>
    rintro R₁ R₂ rfl hdisj; rcases ih₁ R₁ R₂ rfl (by simp_all) with ⟨a, ha, da⟩
    rcases ih₂ R₁ R₂ rfl (by simp_all) with ⟨b, hb, db⟩
    exact ⟨max a b + 1, Nat.succ_le_succ (max_le_max ha hb), .andR da db⟩
  | @boxR _ _ _ _ u _ _ hfresh _ ih =>
    rintro R₁ R₂ rfl hdisj; have huD : u ∉ labelsRel R₂ := fun hu => hfresh (by simp [hu])
    rcases ih _ R₂ (Multiset.cons_add _ _ _).symm (by simp_all) with ⟨h', hh', d'⟩
    exact ⟨h' + 1, Nat.succ_le_succ hh', .boxR (fun hu => hfresh (by simp_all)) d'⟩
  | @serD _ _ Γ₀ w u x hser hfresh hne _ ih =>
    rintro R₁ R₂ rfl hdisj; have huD : u ∉ labelsRel R₂ := fun hu => hfresh (by simp [hu])
    have hfK : u ∉ (ClassicalSequent.mk R₁ Γ₀).labels := fun hu => hfresh (by simp_all)
    by_cases hw : w ∈ labelsRel R₂
    · rcases ih R₁ (⟨w, x, u⟩ ::ₘ R₂) (Multiset.add_cons _ _ _).symm
        (Set.disjoint_left.mpr fun z hz hzD => by
          simp only [labelsRel_cons, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hzD
          rcases hzD with (rfl | rfl) | hzD
          · exact Set.disjoint_left.mp hdisj hz hw
          · exact hfK hz
          · exact Set.disjoint_left.mp hdisj hz hzD) with ⟨k, hk, dk⟩
      exact ⟨k, hk.trans (Nat.le_succ _), dk⟩
    · rcases ih (⟨w, x, u⟩ ::ₘ R₁) R₂ (Multiset.cons_add _ _ _).symm (by simp_all) with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser hfK hne dk⟩
  | @diaR _ _ _ w _ _ _ hpath _ ih =>
    rintro R₁ R₂ rfl hdisj; rcases hpath with ⟨π, hIn, hLang⟩
    rcases propPath_prune_disconnected
      (Set.disjoint_left.mpr fun z hz => Set.disjoint_left.mp hdisj (Or.inl hz))
      (Set.disjoint_left.mp hdisj (by simp)) π hIn with ⟨hInKeep, huD⟩
    rcases ih R₁ R₂ rfl (by simp_all) with ⟨h', hh', d'⟩
    exact ⟨h' + 1, Nat.succ_le_succ hh', .diaR ⟨π, hInKeep, hLang⟩ d'⟩
private theorem ccalc_rename_rel_head [Infinite L] {h : ℕ} {R : RSet L α} {Γ : CCtx L P α}
    {w u : L} {x : ModalChar α} (z : L) (huR : u ∉ labelsRel R) (huw : u ≠ w)
    (hd : CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ⟩) : CCalcDerivLe 𝒜 h ⟨⟨w, x, z⟩ ::ₘ R,
      Γ.map (ClassicalLabeledFormula.mapLabel (by classical exact Function.update id u z))⟩ := by
  classical let f : L → L := Function.update id u z
  rcases ccalc_mapLabel_and_wk h f 0 0 hd with ⟨h', hh', d'⟩
  have hR : R.map (RelAtom.mapLabel f) = R := by
    conv_rhs => rw [← Multiset.map_id R]
    exact Multiset.map_congr rfl fun ⟨a, c, b⟩ hr => by
      simp [f, show a ≠ u from fun e => huR ⟨_, hr, Or.inl e.symm⟩,
        show b ≠ u from fun e => huR ⟨_, hr, Or.inr e.symm⟩]
  rw [zero_add, zero_add, Multiset.map_cons, show RelAtom.mapLabel f ⟨w, x, u⟩ = ⟨w, x, z⟩ by
    simp [f, huw.symm], hR] at d'; exact ⟨h', hh', d'⟩
private theorem mapLabel_update_notMem {Γ : CCtx L P α} {u z : L} (huΓ : u ∉ labelsClassicalCtx Γ) :
    Γ.map (ClassicalLabeledFormula.mapLabel (by classical exact Function.update id u z)) = Γ := by
  classical conv_rhs => rw [← Multiset.map_id Γ]
  exact Multiset.map_congr rfl fun ⟨l, B⟩ hlf => by
    simp [show l ≠ u from fun he => huΓ ⟨⟨l, B⟩, hlf, he.symm⟩]
private def isPosAtom : CF P α → Bool | .posAtom _ => true | _ => false
private def nonAtom : CF P α → Prop | .posAtom _ | .negAtom _ => False | _ => True
private theorem ccalc_transform_hp [Infinite L] (w z : L) (F : CF P α) (R_add : RSet L α)
    (Δ₀ : CCtx L P α) (Pinv : CCtx L P α → Prop)
    (hP_drop : ∀ {lf : ClassicalLabeledFormula L P α} {Γ'},
      isPosAtom lf.form = false → Pinv (lf ::ₘ Γ') → Pinv Γ')
    (hP_cons : ∀ {lf Γ'}, Pinv Γ' → Pinv (lf ::ₘ Γ'))
    (hid : ∀ {R : RSet L α} {Γ : CCtx L P α} {w' : L} {p : P} {u₀ : CCtx L P α}, Pinv Γ →
      ⟨w', .posAtom p⟩ ::ₘ ⟨w', .negAtom p⟩ ::ₘ u₀ = ⟨w, F⟩ ::ₘ Γ →
      CCalcDerivLe 𝒜 0 ⟨R_add + R, Δ₀ + Γ⟩) (hnotDia : ∀ x (C : CF P α), F ≠ C.dia x)
    (hor : ∀ {h₀ R Γ A B}, F = A.or B → CCalcDerivAt 𝒜 h₀ ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ⟩ →
      CCalcDerivLe 𝒜 (h₀ + 1) ⟨R_add + R, Δ₀ + Γ⟩)
    (hand : ∀ {h₁ h₂ R Γ A B}, F = A.and B → CCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A⟩ ::ₘ Γ⟩ →
      CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ⟩ → CCalcDerivLe 𝒜 (max h₁ h₂ + 1) ⟨R_add + R, Δ₀ + Γ⟩)
    (hbox : ∀ {h₀ R Γ u x} {A : CF P α}, F = A.box x →
      u ∉ (ClassicalSequent.mk R (⟨w, A.box x⟩ ::ₘ Γ)).labels →
      CCalcDerivAt 𝒜 h₀ ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ⟩ →
      CCalcDerivLe 𝒜 (h₀ + 1) ⟨R_add + R, Δ₀ + Γ⟩) :
    ∀ {h : ℕ} {R : RSet L α} {Γ : CCtx L P α}, Pinv Γ →
      CCalcDerivAt 𝒜 h ⟨R, ⟨w, F⟩ ::ₘ Γ⟩ → CCalcDerivLe 𝒜 h ⟨R_add + R, Δ₀ + Γ⟩ := by
  classical intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro R Γ hP hd; generalize hΛ : ClassicalSequent.mk R (⟨w, F⟩ ::ₘ Γ) = Λ at hd; cases hd with
    | id _ _ _ _ => injection hΛ with hR hctx; subst hR; exact hid hP hctx.symm
    | @orR h₀ _ _ w' A' B' hd₀ =>
      injection hΛ with hR hctx; subst hR
      rcases multiset_cons_eq_cons hctx.symm with ⟨heq, hΓ⟩ | ⟨Γ', _, rfl, rfl⟩
      · subst hΓ; injection heq with hw hf; subst hw; exact hor hf.symm hd₀
      · rcases ih h₀ (Nat.lt_succ_self _) (hP_cons (hP_cons (hP_drop rfl hP)))
          (ccalcAt_perm hd₀ : CCalcDerivAt 𝒜 h₀ ⟨R, ⟨w, F⟩ ::ₘ ⟨w', A'⟩ ::ₘ ⟨w', B'⟩ ::ₘ Γ'⟩) with
          ⟨h', hh', d'⟩
        exact ⟨h' + 1, Nat.succ_le_succ hh', ccalcAt_perm (.orR
          (ccalcAt_perm d' : CCalcDerivAt 𝒜 h' ⟨R_add + R, ⟨w', A'⟩ ::ₘ ⟨w', B'⟩ ::ₘ (Δ₀ + Γ')⟩))⟩
    | @andR h₁ h₂ _ _ w' A' B' hd₁ hd₂ =>
      injection hΛ with hR hctx; subst hR
      rcases multiset_cons_eq_cons hctx.symm with ⟨heq, hΓ⟩ | ⟨Γ', _, rfl, rfl⟩
      · subst hΓ; injection heq with hw hf; subst hw; exact hand hf.symm hd₁ hd₂
      · rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) (hP_cons (hP_drop rfl hP))
          (ccalcAt_perm hd₁ (Multiset.cons_swap _ _ _)) with ⟨a, ha, da⟩
        rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) (hP_cons (hP_drop rfl hP))
          (ccalcAt_perm hd₂ (Multiset.cons_swap _ _ _)) with ⟨b, hb, db⟩
        exact ⟨max a b + 1, Nat.succ_le_succ (max_le_max ha hb), ccalcAt_perm (.andR
          (ccalcAt_perm da : CCalcDerivAt 𝒜 a ⟨R_add + R, ⟨w', A'⟩ ::ₘ (Δ₀ + Γ')⟩)
          (ccalcAt_perm db : CCalcDerivAt 𝒜 b ⟨R_add + R, ⟨w', B'⟩ ::ₘ (Δ₀ + Γ')⟩))⟩
    | @boxR h₀ _ _ w' u y A' hfresh hd₀ =>
      injection hΛ with hR hctx; subst hR
      rcases multiset_cons_eq_cons hctx.symm with ⟨heq, hΓ⟩ | ⟨Γ', _, rfl, rfl⟩
      · subst hΓ; injection heq with hw hf; subst hw; exact hbox hf.symm hfresh hd₀
      · let S : ClassicalSequent L P α := ⟨R_add + R, ⟨w', A'.box y⟩ ::ₘ ⟨w, F⟩ ::ₘ (Δ₀ + Γ')⟩
        rcases Infinite.exists_notMem_finset (S.labels_finite.insert z).toFinset with ⟨u', hu'⟩
        have hu'S : u' ∉ insert z S.labels := by simpa using hu'
        rcases ccalc_rename_rel_head u' (fun hr => hfresh (Or.inl hr))
          (fun he => hfresh (by subst he; simp)) hd₀ with ⟨h₁, hh₁, d₁⟩
        rw [Multiset.map_cons, show ClassicalLabeledFormula.mapLabel (Function.update id u u')
          ⟨u, A'⟩ = ⟨u', A'⟩ by simp, mapLabel_update_notMem (fun h => hfresh (by simp_all))] at d₁
        rcases ih h₁ (Nat.lt_succ_of_le hh₁) (hP_cons (hP_drop rfl hP))
          (ccalcAt_perm d₁ (Multiset.cons_swap _ _ _)) with ⟨h₂, hh₂, d₂⟩
        have d₂' : CCalcDerivAt 𝒜 h₂ ⟨⟨w', y, u'⟩ ::ₘ (R_add + R), ⟨u', A'⟩ ::ₘ (Δ₀ + Γ')⟩ := by
          rw [← Multiset.add_cons]; exact ccalcAt_perm d₂
        exact ⟨h₂ + 1, Nat.succ_le_succ (hh₂.trans hh₁), ccalcAt_perm (.boxR
          (fun hu => hu'S (Set.mem_insert_of_mem _ (by simp_all [S]))) d₂')⟩
    | @serD h₀ _ _ w' u y hser hfresh hne hd₀ =>
      injection hΛ with hR hctx; subst hR hctx
      let S : ClassicalSequent L P α := ⟨R_add + R, ⟨w, F⟩ ::ₘ (Δ₀ + Γ)⟩
      rcases Infinite.exists_notMem_finset (S.labels_finite.insert w').toFinset with ⟨u', hu'⟩
      have hu'S : u' ∉ insert w' S.labels := by simpa using hu'
      rcases ccalc_rename_rel_head u' (fun hr => hfresh (Or.inl hr)) hne hd₀ with ⟨h₁, hh₁, d₁⟩
      rw [mapLabel_update_notMem (fun h => hfresh (Or.inr h))] at d₁
      rcases ih h₁ (Nat.lt_succ_of_le hh₁) hP d₁ with ⟨h₂, hh₂, d₂⟩
      exact ⟨h₂ + 1, Nat.succ_le_succ (hh₂.trans hh₁), .serD hser
        (fun hu => hu'S (Set.mem_insert_of_mem _ (by simp_all [S])))
        (fun he => hu'S (Set.mem_insert_iff.mpr (Or.inl he)))
        (by rw [← Multiset.add_cons]; exact d₂)⟩
    | @diaR h₀ _ _ w' u y A' hpath hd₀ =>
      injection hΛ with hR hctx; subst hR
      rcases multiset_cons_eq_cons hctx.symm with ⟨heq, _⟩ | ⟨Γ', _, rfl, rfl⟩
      · injection heq with _ hf; exact False.elim (hnotDia y A' hf.symm)
      · rcases ih h₀ (Nat.lt_succ_self _) (hP_cons (hP_cons (hP_drop rfl hP)))
          (ccalcAt_perm hd₀ : CCalcDerivAt 𝒜 h₀ ⟨R, ⟨w, F⟩ ::ₘ ⟨w', A'.dia y⟩ ::ₘ ⟨u, A'⟩ ::ₘ Γ'⟩)
          with ⟨h', hh', d'⟩
        exact ⟨h' + 1, Nat.succ_le_succ hh', ccalcAt_perm (.diaR
          (hasPropPath_mono (fun _ hr => Multiset.mem_add.mpr (Or.inr hr)) hpath)
          (ccalcAt_perm d' : CCalcDerivAt 𝒜 h'
            ⟨R_add + R, ⟨w', A'.dia y⟩ ::ₘ ⟨u, A'⟩ ::ₘ (Δ₀ + Γ')⟩))⟩
private theorem id_nonAtom {w : L} {F : CF P α} (R_add : RSet L α) (Δ₀ : CCtx L P α)
    (hna : nonAtom F) {R : RSet L α} {Γ : CCtx L P α} {w' : L} {p : P} {u₀ : CCtx L P α}
    (hctx : ⟨w', .posAtom p⟩ ::ₘ ⟨w', .negAtom p⟩ ::ₘ u₀ = ⟨w, F⟩ ::ₘ Γ) :
    CCalcDerivLe 𝒜 0 ⟨R_add + R, Δ₀ + Γ⟩ := by
  rcases multiset_cons_eq_cons hctx with ⟨heq, _⟩ | ⟨u₁, _, h₁, rfl⟩
  · injection heq with _ hf; subst hf; exact False.elim hna
  · rcases multiset_cons_eq_cons h₁ with ⟨heq, _⟩ | ⟨u₂, _, rfl, rfl⟩
    · injection heq with _ hf; subst hf; exact False.elim hna
    · exact ⟨0, le_rfl, ccalcAt_perm (.id (R_add + R) (Δ₀ + u₂) w' p)⟩
private theorem ccalc_orR_invert [Infinite L] {h : ℕ} {R : RSet L α} {Γ : CCtx L P α} {w : L}
    {A B : CF P α} (hd : CCalcDerivAt 𝒜 h ⟨R, ⟨w, A.or B⟩ ::ₘ Γ⟩) :
    CCalcDerivLe 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ⟩ := by
  simpa using (ccalc_transform_hp w w (A.or B) 0 (⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ 0) (fun _ => True)
    (fun _ _ => trivial) (fun _ => trivial) (fun _ => id_nonAtom (F := A.or B) 0 _ trivial)
    (fun _ _ hf => nomatch hf) (fun hf d => by
      injection hf with e₁ e₂; subst e₁ e₂; exact ⟨_, Nat.le_succ _, by simpa using d⟩)
    (fun hf => nomatch hf) (fun hf => nomatch hf) trivial hd)
private theorem ccalc_andR_invert [Infinite L] {h : ℕ} {R : RSet L α} {Γ : CCtx L P α} {w : L}
    {A B : CF P α} (hd : CCalcDerivAt 𝒜 h ⟨R, ⟨w, A.and B⟩ ::ₘ Γ⟩) :
    CCalcDerivLe 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ Γ⟩ ∧ CCalcDerivLe 𝒜 h ⟨R, ⟨w, B⟩ ::ₘ Γ⟩ := by
  have part : ∀ C, (C = A ∨ C = B) → CCalcDerivLe 𝒜 h ⟨R, ⟨w, C⟩ ::ₘ Γ⟩ := fun C hC => by
    simpa using (ccalc_transform_hp w w (A.and B) 0 (⟨w, C⟩ ::ₘ 0) (fun _ => True)
      (fun _ _ => trivial) (fun _ => trivial) (fun _ => id_nonAtom (F := A.and B) 0 _ trivial)
      (fun _ _ hf => nomatch hf) (fun hf => nomatch hf) (fun hf d₁ d₂ => by
        injection hf with eA eB; subst eA eB; rcases hC with rfl | rfl
        · exact ⟨_, Nat.le_succ_of_le (le_max_left _ _), by simpa using d₁⟩
        · exact ⟨_, Nat.le_succ_of_le (le_max_right _ _), by simpa using d₂⟩)
      (fun hf => nomatch hf) trivial hd)
  exact ⟨part A (Or.inl rfl), part B (Or.inr rfl)⟩
private theorem ccalc_boxR_invert [Infinite L] {h : ℕ} {R : RSet L α} {Γ : CCtx L P α} {w : L}
    {x : ModalChar α} {A : CF P α} (z : L) (hd : CCalcDerivAt 𝒜 h ⟨R, ⟨w, A.box x⟩ ::ₘ Γ⟩) :
    CCalcDerivLe 𝒜 h ⟨⟨w, x, z⟩ ::ₘ R, ⟨z, A⟩ ::ₘ Γ⟩ := by
  classical
  simpa using (ccalc_transform_hp w z (A.box x) (⟨w, x, z⟩ ::ₘ 0) (⟨z, A⟩ ::ₘ 0) (fun _ => True)
    (fun _ _ => trivial) (fun _ => trivial) (fun _ => id_nonAtom (F := A.box x) _ _ trivial)
    (fun _ _ hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
    (fun {h₀ R₀ Γ₀ u y A'} hf hfresh hd₀ => by
      injection hf with hx hA; subst hx hA
      rcases ccalc_rename_rel_head z (fun hr => hfresh (Or.inl hr))
        (fun he => hfresh (by subst he; simp)) hd₀ with ⟨h', hh', d'⟩
      rw [Multiset.map_cons, show ClassicalLabeledFormula.mapLabel (Function.update id u z)
        ⟨u, A⟩ = ⟨z, A⟩ by simp, mapLabel_update_notMem (fun h => hfresh (by simp_all))] at d'
      exact ⟨h', hh'.trans (Nat.le_succ _), by simpa using d'⟩) trivial hd)
private theorem ccalc_ctr_posAtom [Infinite L] {h : ℕ} {R : RSet L α} {Γ : CCtx L P α} {w : L}
    {p : P} (hd : CCalcDerivAt 𝒜 h ⟨R, ⟨w, .posAtom p⟩ ::ₘ ⟨w, .posAtom p⟩ ::ₘ Γ⟩) :
    CCalcDerivLe 𝒜 h ⟨R, ⟨w, .posAtom p⟩ ::ₘ Γ⟩ := by
  classical
  simpa using (ccalc_transform_hp w w (.posAtom p) 0 0 (fun Δ => ⟨w, .posAtom p⟩ ∈ Δ)
    (fun hna hmem => (Multiset.mem_cons.mp hmem).resolve_left fun he => by
      subst he; exact Bool.noConfusion hna) Multiset.mem_cons_of_mem
    (fun {R₀ Δ _ _ u₀} hmem hctx => by
      have hidMem : ∀ {z q₀}, ⟨z, .posAtom q₀⟩ ∈ Δ → ⟨z, .negAtom q₀⟩ ∈ Δ →
          CCalcDerivLe 𝒜 0 ⟨0 + R₀, 0 + Δ⟩ := fun {z q₀} hp hn => by
        rcases Multiset.exists_cons_of_mem hp with ⟨Δ₁, rfl⟩
        rcases Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hn).resolve_left
          (by rintro ⟨⟩)) with ⟨Δ₂, rfl⟩
        exact ⟨0, le_rfl, by simpa using CCalcDerivAt.id R₀ Δ₂ z q₀⟩
      rcases multiset_cons_eq_cons ((Multiset.cons_swap _ _ u₀).trans hctx) with
        ⟨⟨⟩, _⟩ | ⟨u₁, _, h₁, rfl⟩
      rcases multiset_cons_eq_cons h₁ with ⟨heq, _⟩ | ⟨_, _, _, rfl⟩
      · injection heq with hw hq; injection hq with hqp; subst hw hqp
        exact hidMem hmem (Multiset.mem_cons_self _ _)
      · exact hidMem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _))
    (fun _ _ hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
    (Multiset.mem_cons_self _ _) hd)
private theorem propPath_inGraph_conv_local {R : RSet L α} {a b : L} {π : PropPath L α a b}
    (hπ : π.InGraph (propGraph R)) : π.conv.InGraph (propGraph R) := by
  induction π with
  | emp _ => trivial
  | step _ _ ih =>
    refine (ih hπ.2).append ⟨?_, trivial⟩; rcases hπ.1 with ⟨r, hr, h1 | h2⟩
    · cases h1; exact ⟨r, hr, Or.inr rfl⟩
    · cases h2; exact ⟨r, hr, Or.inl (by simp)⟩
private theorem propPath_inGraph_mono_local {R R' : RSet L α} (hsub : ∀ r ∈ R, r ∈ R') {a b : L}
    {π : PropPath L α a b} (hπ : π.InGraph (propGraph R)) : π.InGraph (propGraph R') := by
  induction π with
  | emp _ => trivial
  | step _ _ ih => exact ⟨let ⟨r, hr, he⟩ := hπ.1; ⟨r, hsub r hr, he⟩, ih hπ.2⟩
private theorem hasPropPath_elim_relAtom {R₀ R : RSet L α} {x z : ModalChar α} {w₀ u₀ a b : L}
    (h₀ : HasPropPath 𝒜 R₀ x w₀ u₀) (hsub : ∀ r ∈ R₀, r ∈ R)
    (hpath : HasPropPath 𝒜 (⟨w₀, x, u₀⟩ ::ₘ R) z a b) : HasPropPath 𝒜 R z a b := by
  rcases h₀ with ⟨π₀, hπ₀G, hπ₀L⟩; rcases hpath with ⟨p, hpG, hpL⟩
  have hfwdG := propPath_inGraph_mono_local hsub hπ₀G
  have hbwdG := propPath_inGraph_conv_local hfwdG
  have hbwdL : GrammarDerives 𝒜 [x.conv] π₀.conv.toStr := by simpa using GrammarDerives.strConv hπ₀L
  suffices ∃ p' : PropPath L α a b, p'.InGraph (propGraph R) ∧ GrammarDerives 𝒜 p.toStr p'.toStr by
    rcases this with ⟨p', hp'G, hp'D⟩; exact ⟨p', hp'G, Relation.ReflTransGen.trans hpL hp'D⟩
  clear hpL; induction p with
  | emp s => exact ⟨.emp s, trivial, .refl⟩
  | step c q ih =>
    rcases hpG with ⟨he, hqG⟩; rcases ih hqG with ⟨q', hq'G, hq'D⟩
    simp only [propGraph_cons, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with (he1 | he2) | heR
    · rcases Prod.mk.inj he1 with ⟨rfl, hcm⟩; rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
      exact ⟨π₀.append q', hfwdG.append hq'G, by
        rw [PropPath.toStr_step, PropPath.toStr_append, ← List.singleton_append]
        exact GrammarDerives.append hπ₀L hq'D⟩
    · rcases Prod.mk.inj he2 with ⟨rfl, hcm⟩; rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
      exact ⟨π₀.conv.append q', hbwdG.append hq'G, by
        rw [PropPath.toStr_step, PropPath.toStr_append, ← List.singleton_append]
        exact GrammarDerives.append hbwdL hq'D⟩
    · exact ⟨.step c q', ⟨heR, hq'G⟩, by
        rw [PropPath.toStr_step, PropPath.toStr_step,
          ← List.singleton_append, ← List.singleton_append]; exact hq'D.append_left [c]⟩
private theorem ccalc_delete_relAtom {h : ℕ} {R : RSet L α} {Γ : CCtx L P α} {w₀ u₀ : L}
    {x : ModalChar α} (hpath₀ : HasPropPath 𝒜 R x w₀ u₀)
    (hd : CCalcDerivAt 𝒜 h ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ⟩) : CCalcDerivLe 𝒜 h ⟨R, Γ⟩ := by
  suffices aux : ∀ {h : ℕ} {Λ : ClassicalSequent L P α}, CCalcDerivAt 𝒜 h Λ →
      ∀ R', Λ.rels = ⟨w₀, x, u₀⟩ ::ₘ R' → (∀ r ∈ R, r ∈ R') →
        CCalcDerivLe 𝒜 h ⟨R', Λ.ctx⟩ from aux hd R rfl fun _ hr => hr
  intro h Λ hd; induction hd with
  | id _ Γ₀ w p => intro R' _ _; exact ⟨0, Nat.zero_le _, .id R' Γ₀ w p⟩
  | orR _ ih =>
    rintro R' rfl hsub; rcases ih R' rfl hsub with ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .orR dk⟩
  | andR _ _ ih₁ ih₂ =>
    rintro R' rfl hsub; rcases ih₁ R' rfl hsub with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ R' rfl hsub with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
  | @boxR _ _ _ w u y _ hfresh _ ih =>
    rintro R' rfl hsub; rcases ih (⟨w, y, u⟩ ::ₘ R') (Multiset.cons_swap _ _ _)
      (fun r hr => Multiset.mem_cons_of_mem (hsub r hr)) with ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .boxR (fun hu => hfresh (by simp_all)) dk⟩
  | @serD _ _ _ w u y hser hfresh hne _ ih =>
    rintro R' rfl hsub; rcases ih (⟨w, y, u⟩ ::ₘ R') (Multiset.cons_swap _ _ _)
      (fun r hr => Multiset.mem_cons_of_mem (hsub r hr)) with ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser (fun hu => hfresh (by simp_all)) hne dk⟩
  | diaR hpath _ ih =>
    rintro R' rfl hsub; rcases ih R' rfl hsub with ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .diaR (hasPropPath_elim_relAtom hpath₀ hsub hpath) dk⟩
private theorem ccalc_cut_step [Infinite L] {w : L} {A : CF P α}
    (hshape : (∃ p, A = .posAtom p) ∨ ∃ x, ∃ B : CF P α, A = B.box x)
    (hid : ∀ {R : RSet L α} {Γ : CCtx L P α} {q : P}, A.neg = .negAtom q →
      CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ ⟨w, .posAtom q⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, ⟨w, .posAtom q⟩ ::ₘ Γ⟩)
    (hdia : ∀ {R : RSet L α} {Γ : CCtx L P α} {u : L} {y : ModalChar α} {D : CF P α},
      A.neg = D.dia y → HasPropPath 𝒜 R y w u →
      CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, ⟨u, D⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, Γ⟩)
    {R : RSet L α} {Γ : CCtx L P α} (d₁ : CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ⟩)
    (d₂ : CCalcDeriv 𝒜 ⟨R, ⟨w, A.neg⟩ ::ₘ Γ⟩) : CCalcDeriv 𝒜 ⟨R, Γ⟩ := by
  suffices aux : ∀ {h : ℕ} {Λ : ClassicalSequent L P α}, CCalcDerivAt 𝒜 h Λ →
      ∀ Γ, Λ.ctx = ⟨w, A.neg⟩ ::ₘ Γ → CCalcDeriv 𝒜 ⟨Λ.rels, ⟨w, A⟩ ::ₘ Γ⟩ →
        CCalcDeriv 𝒜 ⟨Λ.rels, Γ⟩ from let ⟨_, hd₂⟩ := d₂; aux hd₂ Γ rfl d₁
  intro h Λ hd₂; induction hd₂ with
  | id R₀ _ w' q =>
    intro Γ hctx d₁; rcases multiset_cons_eq_cons hctx with ⟨heq, _⟩ | ⟨u₁, _, h₁, rfl⟩
    · exfalso; injection heq with _ hf; rcases hshape with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hf
    · rcases multiset_cons_eq_cons h₁ with ⟨heq, rfl⟩ | ⟨u₂, _, rfl, rfl⟩
      · injection heq with hw hf; subst hw; exact hid hf.symm d₁
      · exact ⟨0, .id R₀ u₂ w' q⟩
  | @orR _ _ _ w' D₁ D₂ _ ih =>
    intro Γ hctx ⟨_, hd₁⟩; rcases multiset_cons_eq_cons hctx with ⟨heq, _⟩ | ⟨Γ', _, rfl, rfl⟩
    · exfalso; injection heq with _ hf; rcases hshape with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hf
    · rcases ccalc_orR_invert (ccalcAt_perm hd₁ (Multiset.cons_swap _ _ _)) with ⟨k, _, dk⟩
      rcases ih (⟨w', D₁⟩ ::ₘ ⟨w', D₂⟩ ::ₘ Γ') (by simp only [← Multiset.singleton_add]; ac_rfl)
        ⟨k, ccalcAt_perm dk⟩ with ⟨m, dm⟩; exact ⟨m + 1, .orR dm⟩
  | @andR _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro Γ hctx ⟨_, hd₁⟩; rcases multiset_cons_eq_cons hctx with ⟨heq, _⟩ | ⟨Γ', _, rfl, rfl⟩
    · exfalso; injection heq with _ hf; rcases hshape with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hf
    · rcases ccalc_andR_invert (ccalcAt_perm hd₁ (Multiset.cons_swap _ _ _)) with
        ⟨⟨k₁, _, dk₁⟩, ⟨k₂, _, dk₂⟩⟩
      rcases ih₁ _ (Multiset.cons_swap _ _ _) ⟨k₁, ccalcAt_perm dk₁ (Multiset.cons_swap _ _ _)⟩ with
        ⟨m₁, dm₁⟩
      rcases ih₂ _ (Multiset.cons_swap _ _ _) ⟨k₂, ccalcAt_perm dk₂ (Multiset.cons_swap _ _ _)⟩ with
        ⟨m₂, dm₂⟩; exact ⟨max m₁ m₂ + 1, .andR dm₁ dm₂⟩
  | @boxR _ _ _ _ u _ _ hfresh _ ih =>
    intro Γ hctx ⟨_, hd₁⟩; rcases multiset_cons_eq_cons hctx with ⟨heq, _⟩ | ⟨Γ', _, rfl, rfl⟩
    · exfalso; injection heq with _ hf; rcases hshape with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hf
    · rcases ccalc_boxR_invert u (ccalcAt_perm hd₁ (Multiset.cons_swap _ _ _)) with ⟨k, _, dk⟩
      rcases ih _ (Multiset.cons_swap _ _ _) ⟨k, ccalcAt_perm dk (Multiset.cons_swap _ _ _)⟩ with
        ⟨m, dm⟩; exact ⟨m + 1, .boxR (fun hu => hfresh (by simp_all)) dm⟩
  | @serD _ _ _ _ _ _ hser hfresh hne _ ih =>
    intro Γ hctx d₁
    rcases ih Γ hctx (ccalc_of_le (Multiset.le_cons_self _ _) le_rfl d₁) with ⟨m, dm⟩
    exact ⟨m + 1, .serD hser (fun hu => hfresh (by subst hctx; simp_all)) hne dm⟩
  | @diaR _ _ Γ₀ w' u y D hpath _ ih =>
    intro Γ hctx d₁; rcases multiset_cons_eq_cons hctx with ⟨heq, hΓeq⟩ | ⟨Γ', _, rfl, rfl⟩
    · subst hΓeq; injection heq with hw hf; subst hw; rcases ccalc_wkR u D d₁ with ⟨hwk, dwk⟩
      exact hdia hf.symm hpath d₁ (ih (⟨u, D⟩ ::ₘ Γ₀) (by rw [hf])
        ⟨hwk, ccalcAt_perm dwk (Multiset.cons_swap _ _ _)⟩)
    · rcases ccalc_wkR u D d₁ with ⟨hwk, dwk⟩
      rcases ih (⟨w', D.dia y⟩ ::ₘ ⟨u, D⟩ ::ₘ Γ') (by simp only [← Multiset.singleton_add]; ac_rfl)
        ⟨hwk, ccalcAt_perm dwk⟩ with ⟨m, dm⟩; exact ⟨m + 1, .diaR hpath dm⟩

/-- Admissibility of the classical cut rule $(\mathrm{cut}_\mathrm{C})$ in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalc_cut [Infinite L] {R : Multiset (RelAtom L α)}
    {Γ : Multiset (ClassicalLabeledFormula L P α)} {w : L} {A : ClassicalFormula P α}
    (d₁ : CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ⟩) (d₂ : CCalcDeriv 𝒜 ⟨R, ⟨w, A.neg⟩ ::ₘ Γ⟩) :
    CCalcDeriv 𝒜 ⟨R, Γ⟩ := by
  suffices aux : ∀ c {A : CF P α}, A.complexity = c → ∀ {R : RSet L α} {Γ : CCtx L P α} {w : L},
      CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, ⟨w, A.neg⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, Γ⟩
    from aux A.complexity rfl d₁ d₂
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro A hc R Γ w d₁ d₂; subst hc
    have hAtom : ∀ {p : P} {R₀ : RSet L α} {Γ₀ : CCtx L P α} {z : L},
        CCalcDeriv 𝒜 ⟨R₀, ⟨z, .posAtom p⟩ ::ₘ Γ₀⟩ → CCalcDeriv 𝒜 ⟨R₀, ⟨z, .negAtom p⟩ ::ₘ Γ₀⟩ →
        CCalcDeriv 𝒜 ⟨R₀, Γ₀⟩ := fun {p _ _ z} e₁ e₂ =>
      ccalc_cut_step (w := z) (A := .posAtom p) (Or.inl ⟨p, rfl⟩) (fun hf ⟨_, dk⟩ => by
        injection hf with hq; subst hq; rcases ccalc_ctr_posAtom dk with ⟨m, _, dm⟩; exact ⟨m, dm⟩)
        (fun hf => nomatch hf) e₁ e₂
    have hOr : ∀ {B C : CF P α}, B.complexity < A.complexity → C.complexity < A.complexity →
        CCalcDeriv 𝒜 ⟨R, ⟨w, B.or C⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, ⟨w, (B.or C).neg⟩ ::ₘ Γ⟩ →
        CCalcDeriv 𝒜 ⟨R, Γ⟩ := fun {B C} hB hC ⟨_, e₁⟩ ⟨_, e₂⟩ => by
      rcases ccalc_orR_invert e₁ with ⟨k₁, _, dk₁⟩
      rcases ccalc_andR_invert e₂ with ⟨⟨kB, _, dkB⟩, ⟨kC, _, dkC⟩⟩
      rcases ccalc_wkR w C ⟨kB, dkB⟩ with ⟨kw, dkw⟩
      exact ih C.complexity hC rfl (ih B.complexity hB rfl ⟨k₁, dk₁⟩
        ⟨kw, ccalcAt_perm dkw (Multiset.cons_swap _ _ _)⟩) ⟨kC, dkC⟩
    have hBox : ∀ {x : ModalChar α} {B : CF P α} (hB : B.complexity < A.complexity)
        {R₀ : RSet L α} {Γ₀ : CCtx L P α} {z : L}, CCalcDeriv 𝒜 ⟨R₀, ⟨z, B.box x⟩ ::ₘ Γ₀⟩ →
        CCalcDeriv 𝒜 ⟨R₀, ⟨z, B.neg.dia x⟩ ::ₘ Γ₀⟩ → CCalcDeriv 𝒜 ⟨R₀, Γ₀⟩ :=
      fun {x B} hB {_ _ z} e₁ e₂ => ccalc_cut_step (w := z) (A := B.box x) (Or.inr ⟨x, B, rfl⟩)
        (fun hf => nomatch hf) (fun hf hpath ⟨_, dk₁⟩ f₂ => by
          injection hf with hy hD; subst hy; rw [← hD] at f₂
          rcases ccalc_boxR_invert _ dk₁ with ⟨_, _, dk₂⟩
          rcases ccalc_delete_relAtom hpath dk₂ with ⟨k₃, _, dk₃⟩
          exact ih B.complexity hB rfl ⟨k₃, dk₃⟩ f₂) e₁ e₂
    cases A with
    | posAtom _ => exact hAtom d₁ d₂
    | negAtom _ => exact hAtom d₂ d₁
    | or B C =>
      exact hOr (by change B.complexity < _ + _ + 1; omega)
        (by change C.complexity < _ + _ + 1; omega) d₁ d₂
    | and B C =>
      exact hOr (B := B.neg) (C := C.neg)
        (by rw [ClassicalFormula.complexity_neg]; change B.complexity < _ + _ + 1; omega)
        (by rw [ClassicalFormula.complexity_neg]; change C.complexity < _ + _ + 1; omega)
        d₂ (by rw [← cneg_and, ClassicalFormula.neg_neg]; exact d₁)
    | box _ _ => exact hBox (Nat.lt_succ_self _) d₁ d₂
    | dia x B =>
      exact hBox (B := B.neg) (by rw [ClassicalFormula.complexity_neg]; exact Nat.lt_succ_self _)
        d₂ (by rw [ClassicalFormula.neg_neg]; exact d₁)

/-- Admissibility of labeled formula contraction in $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalc_ctrForm [Infinite L] {R : Multiset (RelAtom L α)}
    {lf : ClassicalLabeledFormula L P α} {Γ : Multiset (ClassicalLabeledFormula L P α)}
    (hd : CCalcDeriv 𝒜 ⟨R, lf ::ₘ lf ::ₘ Γ⟩) : CCalcDeriv 𝒜 ⟨R, lf ::ₘ Γ⟩ := by
  rcases lf with ⟨w, A⟩
  exact ccalc_cut hd (Multiset.cons_swap ⟨w, A⟩ ⟨w, A.neg⟩ Γ ▸ ccalc_gen_id R Γ w A)

private theorem d_ctr_mem [Infinite L] {R : RSet L α} {Γ : CCtx L P α}
    {lf : ClassicalLabeledFormula L P α} (hlf : lf ∈ Γ) (hd : CCalcDeriv 𝒜 ⟨R, lf ::ₘ Γ⟩) :
    CCalcDeriv 𝒜 ⟨R, Γ⟩ := by
  classical rcases Multiset.exists_cons_of_mem hlf with ⟨_, rfl⟩; exact ccalc_ctrForm hd
private theorem d_id_mem [Infinite L] {R : RSet L α} {Γ : CCtx L P α} (w : L) (A : CF P α)
    (h₁ : ⟨w, A⟩ ∈ Γ := by simp) (h₂ : ⟨w, A.neg⟩ ∈ Γ := by simp) : CCalcDeriv 𝒜 ⟨R, Γ⟩ :=
  d_ctr_mem h₂ (d_ctr_mem (Multiset.mem_cons_of_mem h₁) (ccalc_gen_id R Γ w A))
private theorem d_imp_mem [Infinite L] {R : RSet L α} {Γ : CCtx L P α} (w : L) (A B : CF P α)
    (h : ⟨w, A.imp B⟩ ∈ Γ) (hd : CCalcDeriv 𝒜 ⟨R, ⟨w, A.neg⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ⟩) :
    CCalcDeriv 𝒜 ⟨R, Γ⟩ := d_ctr_mem h (let ⟨k, dk⟩ := hd; ⟨k + 1, .orR dk⟩)
private theorem d_and_mem [Infinite L] {R : RSet L α} {Γ : CCtx L P α} (w : L) (A B : CF P α)
    (h : ⟨w, A.and B⟩ ∈ Γ) (d₁ : CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ⟩)
    (d₂ : CCalcDeriv 𝒜 ⟨R, ⟨w, B⟩ ::ₘ Γ⟩) : CCalcDeriv 𝒜 ⟨R, Γ⟩ :=
  d_ctr_mem h (let ⟨k₁, dk₁⟩ := d₁; let ⟨k₂, dk₂⟩ := d₂; ⟨max k₁ k₂ + 1, .andR dk₁ dk₂⟩)
private theorem d_dia_mem [Infinite L] {R : RSet L α} {Γ : CCtx L P α} (w u : L) (x : ModalChar α)
    (A : CF P α) (h : ⟨w, A.dia x⟩ ∈ Γ) (hp : HasPropPath 𝒜 R x w u)
    (hd : CCalcDeriv 𝒜 ⟨R, ⟨u, A⟩ ::ₘ Γ⟩) : CCalcDeriv 𝒜 ⟨R, Γ⟩ :=
  let ⟨k, dk⟩ := ccalc_wkR w (A.dia x) hd; d_ctr_mem h ⟨k + 1, .diaR hp dk⟩
private theorem ccalc_ipa_boxStr [Infinite L] (s : List (ModalChar α)) (A D : CF P α) :
    ∀ (R : RSet L α) (w₀ w : L) (π : PropPath L α w₀ w), π.InGraph (propGraph R) →
      (∀ u R' (q : PropPath L α w₀ u), q.InGraph (propGraph R') → q.toStr = π.toStr ++ s →
        CCalcDeriv 𝒜 ⟨R', ⟨u, A.neg⟩ ::ₘ ⟨w₀, D⟩ ::ₘ 0⟩) →
      CCalcDeriv 𝒜 ⟨R, ⟨w, ClassicalFormula.boxStr s A.neg⟩ ::ₘ ⟨w₀, D⟩ ::ₘ 0⟩ := by
  induction s with
  | nil => intro R w₀ w π hπG hk; exact hk w R π hπG (by simp)
  | cons y s ih =>
    intro R w₀ w π hπG hk; let B := ClassicalFormula.boxStr s A.neg
    let S : ClassicalSequent L P α := ⟨R, ⟨w, B.box y⟩ ::ₘ ⟨w₀, D⟩ ::ₘ 0⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨v, hv⟩
    rcases ih (⟨w, y, v⟩ ::ₘ R) w₀ v (π.append (.step y (.emp v))) ((propPath_inGraph_mono_local
      (fun _ hr => Multiset.mem_cons_of_mem hr) hπG).append
        ⟨⟨⟨w, y, v⟩, Multiset.mem_cons_self _ _, Or.inl rfl⟩, trivial⟩) (fun u R' q hqG hqS =>
      hk u R' q hqG (by simpa [List.append_assoc] using hqS)) with ⟨h', d'⟩
    exact ⟨h' + 1, .boxR (by simpa [S] using hv) d'⟩

/-- Every theorem of $\mathsf{K_m}(\Sigma, \mathcal{A})$ is derivable in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalcDeriv_of_kmThm [Infinite L] (w : L) {A : ClassicalFormula P α} (h : KmThm 𝒜 A) :
    CCalcDeriv 𝒜 ⟨0, {⟨w, A⟩}⟩ := by
  suffices CCalcDeriv 𝒜 ⟨0, ⟨w, A⟩ ::ₘ 0⟩ by simpa using this
  induction h with
  | axK A B => exact d_imp_mem w A (B.imp A) (by simp) (d_imp_mem w B A (by simp) (d_id_mem w A))
  | axS A B C =>
    refine d_imp_mem w (A.imp (B.imp C)) ((A.imp B).imp (A.imp C)) (by simp) <|
      d_imp_mem w (A.imp B) (A.imp C) (by simp) <| d_imp_mem w A C (by simp) ?_
    rw [show (A.imp B).neg = A.and B.neg by simp [cimp_eq],
      show (A.imp (B.imp C)).neg = A.and (B.and C.neg) by simp [cimp_eq]]
    exact d_and_mem w A B.neg (by simp) (d_id_mem w A) <|
      d_and_mem w A (B.and C.neg) (by simp) (d_id_mem w A) <|
      d_and_mem w B C.neg (by simp) (d_id_mem w B) (d_id_mem w C)
  | axContra A B =>
    refine d_imp_mem w (A.neg.imp B.neg) (B.imp A) (by simp) <| d_imp_mem w B A (by simp) ?_
    rw [show (A.neg.imp B.neg).neg = A.neg.and B by simp [cimp_eq]]
    exact d_and_mem w A.neg B (by simp) (d_id_mem w A) (d_id_mem w B)
  | axA1 x A B =>
    refine d_imp_mem w ((A.imp B).box x) ((A.box x).imp (B.box x)) (by simp) <|
      d_imp_mem w (A.box x) (B.box x) (by simp) ?_
    let Γ₀ : CCtx L P α := ⟨w, (A.box x).neg⟩ ::ₘ ⟨w, ((A.imp B).box x).neg⟩ ::ₘ
      ⟨w, (A.box x).imp (B.box x)⟩ ::ₘ ⟨w, ((A.imp B).box x).imp ((A.box x).imp (B.box x))⟩ ::ₘ 0
    let S : ClassicalSequent L P α := ⟨0, ⟨w, B.box x⟩ ::ₘ Γ₀⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    let hp : HasPropPath 𝒜 (⟨w, x, u⟩ ::ₘ 0) x w u :=
      hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)
    rcases d_dia_mem (R := ⟨w, x, u⟩ ::ₘ 0) (Γ := ⟨u, B⟩ ::ₘ Γ₀) w u x A.neg (by simp [Γ₀]) hp <|
      d_dia_mem w u x (A.and B.neg) (by simp [Γ₀, cimp_eq]) hp <| d_and_mem u A B.neg (by simp)
        (d_id_mem u A) (d_id_mem u B) with ⟨kb, dkb⟩
    exact ⟨kb + 1, ccalcAt_perm (.boxR (by simpa [S] using hu) dkb) (Multiset.cons_swap _ _ _)⟩
  | axA2 x A =>
    let S : ClassicalSequent L P α := ⟨0, ⟨w, (A.dia x.conv).box x⟩ ::ₘ ⟨w, A.neg⟩ ::ₘ 0⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    have hp : HasPropPath 𝒜 (⟨w, x, u⟩ ::ₘ 0) x.conv u w :=
      ⟨.step x.conv (.emp w), ⟨⟨⟨w, x, u⟩, Multiset.mem_cons_self _ _, Or.inr rfl⟩, trivial⟩,
        singleton_mem_charLang 𝒜 x.conv⟩
    rcases d_dia_mem (R := ⟨w, x, u⟩ ::ₘ 0) (Γ := ⟨u, A.dia x.conv⟩ ::ₘ ⟨w, A.neg⟩ ::ₘ 0) u w
      x.conv A (by simp) hp (d_id_mem w A) with ⟨k, dk⟩
    exact ⟨k + 2, .orR (ccalcAt_perm (.boxR (by simpa [S] using hu) dk) (Multiset.cons_swap _ _ _))⟩
  | @axExt ax hax A =>
    cases ax with
    | ser x =>
      let S : ClassicalSequent L P α := ⟨0, ⟨w, A.neg.dia x⟩ ::ₘ ⟨w, A.dia x⟩ ::ₘ 0⟩
      rcases Infinite.exists_notMem_finset (S.labels_finite.insert w).toFinset with ⟨u, hu⟩
      have hu' : u ∉ insert w S.labels := by simpa using hu
      let hp : HasPropPath 𝒜 (⟨w, x, u⟩ ::ₘ 0) x w u :=
        hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)
      rcases d_dia_mem (R := ⟨w, x, u⟩ ::ₘ 0) (Γ := ⟨w, A.neg.dia x⟩ ::ₘ ⟨w, A.dia x⟩ ::ₘ 0) w u x
        A.neg (by simp) hp (d_dia_mem w u x A (by simp) hp (d_id_mem u A)) with ⟨k, dk⟩
      exact ⟨k + 2, .orR (.serD hax (fun h => hu' (Set.mem_insert_of_mem _ h))
        (fun h => hu' (Set.mem_insert_iff.mpr (Or.inl h))) dk)⟩
    | ipa s x =>
      change CCalcDeriv 𝒜 ⟨0, ⟨w, (ClassicalFormula.diaStr s A).neg.or (A.dia x)⟩ ::ₘ 0⟩
      rw [ClassicalFormula.neg_diaStr]
      rcases ccalc_ipa_boxStr (𝒜 := 𝒜) s A (A.dia x) 0 w w (.emp w) trivial
        (fun u R' q hqG hqS => d_dia_mem w u x A (by simp)
          ⟨q, hqG, (by simpa using hqS : q.toStr = s) ▸
            Relation.ReflTransGen.single (OneStepDerives.of_rule (Or.inl hax))⟩
          (d_id_mem u A)) with ⟨k, dk⟩; exact ⟨k + 1, .orR dk⟩
  | mp _ _ ihA ihAB =>
    rcases ihAB with ⟨_, dAB⟩; rcases ccalc_orR_invert dAB with ⟨k, _, dk⟩
    rcases ccalc_wkR w _ ihA with ⟨kw, dkw⟩
    exact ccalc_cut ⟨kw, ccalcAt_perm dkw (Multiset.cons_swap _ _ _)⟩ ⟨k, dk⟩
  | @nec x A _ ih =>
    let S : ClassicalSequent L P α := ⟨0, ⟨w, A.box x⟩ ::ₘ 0⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    rcases ih with ⟨h₀, d₀⟩
    rcases ccalc_mapLabel_and_wk h₀ (fun _ => u) (⟨w, x, u⟩ ::ₘ 0) 0 d₀ with ⟨k, _, dk⟩
    exact ⟨k + 1, .boxR (by simpa [S] using hu) (by simpa using dk)⟩
end SequentHelpers
section CanonicalCompleteness
variable {P : Type u} {α : Type v} {𝒜 : Set (AxiomSchema α)}
private def ClassicalFormula.someAtom : CF P α → P
  | .posAtom p | .negAtom p => p | .or A _ | .and A _ | .dia _ A | .box _ A => A.someAtom
private theorem KmThm.imp_refl (A : CF P α) : KmThm 𝒜 (A.imp A) :=
  .mp (.axK A A) (.mp (.axK A (A.imp A)) (.axS A (A.imp A) A))
private theorem KmThm.wk {A : CF P α} (B : CF P α) (h : KmThm 𝒜 A) : KmThm 𝒜 (B.imp A) :=
  .mp h (.axK A B)
private theorem KmThm.imp_trans {A B C : CF P α} (h₁ : KmThm 𝒜 (A.imp B))
    (h₂ : KmThm 𝒜 (B.imp C)) : KmThm 𝒜 (A.imp C) := .mp h₁ (.mp (KmThm.wk A h₂) (.axS A B C))
private theorem KmThm.imp_swap {A B C : CF P α} (h : KmThm 𝒜 (A.imp (B.imp C))) :
    KmThm 𝒜 (B.imp (A.imp C)) := KmThm.imp_trans (.axK B A) (.mp h (.axS A B C))
private theorem KmThm.ex_falso (A B : CF P α) : KmThm 𝒜 (A.neg.imp (A.imp B)) :=
  KmThm.imp_trans (.axK A.neg B.neg) (.axContra B A)
private theorem KmThm.bot_neg (p₀ : P) : KmThm 𝒜 (ClassicalFormula.bot p₀ : CF P α).neg :=
  KmThm.imp_refl (.posAtom p₀)
private theorem KmThm.bot_elim (p₀ : P) (A : CF P α) : KmThm 𝒜 ((ClassicalFormula.bot p₀).imp A) :=
  .mp (KmThm.bot_neg p₀) (KmThm.ex_falso (.bot p₀) A)
private theorem KmThm.imp_mono_right (C : CF P α) {A B : CF P α} (h : KmThm 𝒜 (A.imp B)) :
    KmThm 𝒜 ((C.imp A).imp (C.imp B)) := .mp (KmThm.wk C h) (.axS C A B)
private inductive KmDed (𝒜 : Set (AxiomSchema α)) (Γ : Set (CF P α)) : CF P α → Prop
  | hyp {A} : A ∈ Γ → KmDed 𝒜 Γ A | thm {A} : KmThm 𝒜 A → KmDed 𝒜 Γ A
  | mp {A B} : KmDed 𝒜 Γ A → KmDed 𝒜 Γ (A.imp B) → KmDed 𝒜 Γ B
private theorem KmDed.mono {Γ Δ : Set (CF P α)} (hsub : Γ ⊆ Δ) {B : CF P α}
    (hd : KmDed 𝒜 Γ B) : KmDed 𝒜 Δ B := by
  induction hd with
  | hyp hm => exact .hyp (hsub hm) | thm ht => exact .thm ht | mp _ _ a b => exact .mp a b
private theorem kmDed_insert_iff {Γ : Set (CF P α)} {A B : CF P α} :
    KmDed 𝒜 (insert A Γ) B ↔ KmDed 𝒜 Γ (A.imp B) := by
  refine ⟨fun hd => ?_, fun hd => .mp (.hyp (Set.mem_insert A Γ)) (hd.mono (Set.subset_insert _ _))⟩
  induction hd with
  | hyp hm =>
    exact hm.elim (fun h => h ▸ .thm (.imp_refl _)) fun hΓ => .mp (.hyp hΓ) (.thm (.axK _ A))
  | thm ht => exact .thm (.wk A ht)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ (.mp ih₂ (.thm (.axS A _ _)))
private theorem kmDed_empty_iff {B : CF P α} : KmDed 𝒜 ∅ B ↔ KmThm 𝒜 B :=
  ⟨fun hd => by
    induction hd with | hyp hm => nomatch hm | thm ht => exact ht | mp _ _ a b => exact .mp a b,
   .thm⟩
private theorem KmThm.not_imp_self (B : CF P α) : KmThm 𝒜 ((B.neg.imp B).imp B) := by
  let D : CF P α := B.neg.imp B
  have hBn : KmDed 𝒜 (insert B.neg (insert D ∅)) B.neg := .hyp (Set.mem_insert _ _)
  have hD : KmDed 𝒜 (insert B.neg (insert D ∅)) D :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact kmDed_empty_iff.mp (kmDed_insert_iff.mp (.mp (.hyp (Set.mem_insert _ _))
    (.mp (kmDed_insert_iff.mp (.mp (.mp hBn hD) (.mp hBn (.thm (.ex_falso B D.neg)))))
      (.thm (.axContra B D)))))
private theorem kmDed_by_contra (p₀ : P) {Γ : Set (CF P α)} {A : CF P α}
    (h : KmDed 𝒜 (insert A.neg Γ) (.bot p₀)) : KmDed 𝒜 Γ A :=
  .mp (.mp (kmDed_insert_iff.mp h) (.thm (.imp_mono_right A.neg (.bot_elim p₀ A))))
    (.thm (.not_imp_self A))
private structure ClassicalMCS (P : Type u) (α : Type v) (𝒜 : Set (AxiomSchema α)) (p₀ : P) where
  carrier : Set (CF P α)
  consist : ¬ KmDed 𝒜 carrier (.bot p₀)
  closed : ∀ A, KmDed 𝒜 carrier A → A ∈ carrier
  complete : ∀ A, A ∈ carrier ∨ A.neg ∈ carrier
private theorem exists_classicalMCS (p₀ : P) {Γ : Set (CF P α)}
    (hcons : ¬ KmDed 𝒜 Γ (.bot p₀)) : ∃ u : ClassicalMCS P α 𝒜 p₀, Γ ⊆ u.carrier := by
  let 𝒮 : Set (Set (CF P α)) := {T | Γ ⊆ T ∧ ¬ KmDed 𝒜 T (.bot p₀)}
  have hcf : ∀ {c : Set (Set (CF P α))}, IsChain (· ⊆ ·) c → ∀ {T₀ : Set (CF P α)}, T₀ ∈ c →
      ∀ {B}, KmDed 𝒜 (⋃₀ c) B → ∃ T ∈ c, KmDed 𝒜 T B := by
    intro c hc T₀ hT₀ B hd; induction hd with
    | hyp hm => rcases Set.mem_sUnion.mp hm with ⟨T, hTc, hBT⟩; exact ⟨T, hTc, .hyp hBT⟩
    | thm ht => exact ⟨T₀, hT₀, .thm ht⟩
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨T₁, hT₁, d₁⟩; rcases ih₂ with ⟨T₂, hT₂, d₂⟩
      exact (hc.total hT₁ hT₂).elim (fun h₁₂ => ⟨T₂, hT₂, .mp (d₁.mono h₁₂) d₂⟩)
        (fun h₂₁ => ⟨T₁, hT₁, .mp d₁ (d₂.mono h₂₁)⟩)
  rcases zorn_subset_nonempty 𝒮 (fun c hcS hch ⟨T₀, hT₀⟩ =>
    ⟨⋃₀ c, ⟨Set.Subset.trans (hcS hT₀).1 (Set.subset_sUnion_of_mem hT₀),
      fun hd => let ⟨T, hTc, dT⟩ := hcf hch hT₀ hd; (hcS hTc).2 dT⟩,
      fun _ => Set.subset_sUnion_of_mem⟩) Γ ⟨Set.Subset.rfl, hcons⟩ with ⟨T, hΓT, hTmax⟩
  have hcl : ∀ A, KmDed 𝒜 T A → A ∈ T := fun A hA =>
    (hTmax.eq_of_subset ⟨Set.Subset.trans hTmax.prop.1 (Set.subset_insert A T),
      fun hb => hTmax.prop.2 (.mp hA (kmDed_insert_iff.mp hb))⟩
      (Set.subset_insert A T)) ▸ Set.mem_insert A T
  refine ⟨⟨T, hTmax.prop.2, hcl, fun A => ?_⟩, hΓT⟩
  by_cases hn : KmDed 𝒜 (insert A.neg T) (.bot p₀)
  · exact Or.inl (hcl A (kmDed_by_contra p₀ hn))
  · exact Or.inr ((hTmax.eq_of_subset ⟨Set.Subset.trans hTmax.prop.1 (Set.subset_insert A.neg T),
      hn⟩ (Set.subset_insert A.neg T)) ▸ Set.mem_insert A.neg T)
private theorem ClassicalMCS.neg_mem_iff {p₀ : P} (w : ClassicalMCS P α 𝒜 p₀) (A : CF P α) :
    A.neg ∈ w.carrier ↔ A ∉ w.carrier :=
  ⟨fun hAn hA => w.consist (.mp (.hyp hA) (.mp (.hyp hAn) (.thm (.ex_falso A (.bot p₀))))),
   fun hA => (w.complete A).resolve_left hA⟩
private theorem ClassicalMCS.mp_thm {p₀ : P} (w : ClassicalMCS P α 𝒜 p₀) {A B : CF P α}
    (hA : A ∈ w.carrier) (h : KmThm 𝒜 (A.imp B)) : B ∈ w.carrier :=
  w.closed B (.mp (.hyp hA) (.thm h))
private theorem ClassicalMCS.or_mem_iff {p₀ : P} (w : ClassicalMCS P α 𝒜 p₀) (A B : CF P α) :
    A.or B ∈ w.carrier ↔ A ∈ w.carrier ∨ B ∈ w.carrier := by
  rw [show A.or B = A.neg.imp B by simp [cimp_eq]]
  refine ⟨fun hor => ?_, fun h => h.elim
    (fun hA => w.mp_thm hA (.imp_swap (.ex_falso A B))) (fun hB => w.mp_thm hB (.axK B _))⟩
  by_cases hA : A ∈ w.carrier; · exact Or.inl hA
  exact Or.inr (w.closed B (.mp (.hyp ((w.neg_mem_iff A).mpr hA)) (.hyp hor)))
private def canonClassicalRel {p₀ : P} (x : ModalChar α) (w u : ClassicalMCS P α 𝒜 p₀) : Prop :=
  ∀ B, B.box x ∈ w.carrier → B ∈ u.carrier
private theorem canonClassicalRel_dia {p₀ : P} {x : ModalChar α} {w u : ClassicalMCS P α 𝒜 p₀}
    (hrel : canonClassicalRel x w u) {B : CF P α} (hB : B ∈ u.carrier) : B.dia x ∈ w.carrier := by
  rw [← ClassicalFormula.neg_neg (B.dia x), cneg_dia, w.neg_mem_iff]
  exact fun hbox => (u.neg_mem_iff B).mp (hrel B.neg hbox) hB
private theorem exists_canonClassicalRel_of_not_box {p₀ : P} (w : ClassicalMCS P α 𝒜 p₀)
    (x : ModalChar α) {B : CF P α} (hnot : B.box x ∉ w.carrier) :
    ∃ u : ClassicalMCS P α 𝒜 p₀, canonClassicalRel x w u ∧ B ∉ u.carrier := by
  have hbox_ded : ∀ {D}, KmDed 𝒜 {C | C.box x ∈ w.carrier} D → D.box x ∈ w.carrier := fun hd => by
    induction hd with
    | hyp hm => exact hm | thm ht => exact w.closed _ (.thm (.nec x ht))
    | mp _ _ ih₁ ih₂ => exact w.closed _ (.mp (.hyp ih₁) (.hyp (w.mp_thm ih₂ (.axA1 x _ _))))
  rcases exists_classicalMCS p₀ (fun hb => hnot (hbox_ded (kmDed_by_contra p₀ hb))) with ⟨u, hsub⟩
  exact ⟨u, fun C hC => hsub (Set.mem_insert_of_mem B.neg hC),
    (u.neg_mem_iff B).mp (hsub (Set.mem_insert B.neg _))⟩
private def canonClassicalModel (𝒜 : Set (AxiomSchema α)) (p₀ : P) :
    ClassicalModel (ClassicalMCS P α 𝒜 p₀) P α where
  nonempty := by
    let unitM : ClassicalModel Unit P α := ⟨⟨()⟩, fun _ _ _ => True, fun _ => ∅, fun _ _ _ => .rfl⟩
    have hExt : IsClassicalExtModel 𝒜 unitM := fun ax _ => by
      cases ax <;> [exact fun _ => ⟨(), trivial⟩; exact fun _ _ _ => trivial]
    rcases exists_classicalMCS p₀ (Γ := ∅) (fun hb => by
      have hf := kmThm_sound (kmDed_empty_iff.mp hb) unitM hExt (); exact hf.2 hf.1) with ⟨u, _⟩
    exact ⟨u⟩
  rel := canonClassicalRel
  val w := {p | ClassicalFormula.posAtom p ∈ w.carrier}
  f3 x w u := by
    have aux : ∀ (y : ModalChar α) (a b : ClassicalMCS P α 𝒜 p₀),
        canonClassicalRel y a b → canonClassicalRel y.conv b a := fun y a b h B hB => by
      by_contra hBn; exact (b.neg_mem_iff (B.box y.conv)).mp
        (h _ (a.mp_thm ((a.neg_mem_iff B).mpr hBn) (.axA2 y B.neg))) hB
    exact ⟨aux x w u, fun h => by simpa using aux x.conv u w h⟩
private theorem classicalForces_canon_iff {p₀ : P} (w : ClassicalMCS P α 𝒜 p₀) (A : CF P α) :
    ClassicalForces (canonClassicalModel 𝒜 p₀) w A ↔ A ∈ w.carrier := by
  induction A generalizing w with
  | posAtom _ => rfl | negAtom p => exact (w.neg_mem_iff (.posAtom p)).symm
  | or A B ihA ihB =>
    change (ClassicalForces _ w A ∨ ClassicalForces _ w B) ↔ A.or B ∈ w.carrier
    rw [ihA, ihB, w.or_mem_iff]
  | and A B ihA ihB =>
    change (ClassicalForces _ w A ∧ ClassicalForces _ w B) ↔ A.and B ∈ w.carrier
    rw [ihA, ihB, ← ClassicalFormula.neg_neg (A.and B), cneg_and, w.neg_mem_iff, w.or_mem_iff,
      w.neg_mem_iff, w.neg_mem_iff]; tauto
  | box x A ih =>
    change (∀ u, canonClassicalRel x w u → ClassicalForces _ u A) ↔ A.box x ∈ w.carrier
    simp only [ih]; refine ⟨fun h => by_contra fun hnot => ?_, fun hbox u hrel => hrel A hbox⟩
    rcases exists_canonClassicalRel_of_not_box w x hnot with ⟨u, hrel, hAu⟩; exact hAu (h u hrel)
  | dia x A ih =>
    change (∃ u, canonClassicalRel x w u ∧ ClassicalForces _ u A) ↔ A.dia x ∈ w.carrier
    simp only [ih]; refine ⟨fun ⟨u, hrel, hAu⟩ => canonClassicalRel_dia hrel hAu, fun hdia => ?_⟩
    rcases exists_canonClassicalRel_of_not_box w x
      (fun hbox => (w.neg_mem_iff (A.neg.box x)).mp (by simpa using hdia) hbox) with ⟨u, hrel, hAnu⟩
    exact ⟨u, hrel, by_contra fun hAu => hAnu ((u.neg_mem_iff A).mpr hAu)⟩
private theorem canonClassicalModel_isExt (𝒜 : Set (AxiomSchema α)) (p₀ : P) :
    IsClassicalExtModel 𝒜 (canonClassicalModel (P := P) 𝒜 p₀) := by
  have hStr : ∀ (s : List (ModalChar α)) {w u : ClassicalMCS P α 𝒜 p₀},
      (canonClassicalModel 𝒜 p₀).relStr s w u → ∀ {B}, B ∈ u.carrier →
      ClassicalFormula.diaStr s B ∈ w.carrier := fun s => by
    induction s with
    | nil => rintro w u rfl B hB; exact hB
    | cons _ _ ih => rintro w u ⟨_, hwv, hvu⟩ B hB; exact canonClassicalRel_dia hwv (ih hvu hB)
  intro ax hax; cases ax with
  | ser x =>
    intro w; let topF : CF P α := (ClassicalFormula.bot p₀).neg
    have htopDia : topF.dia x ∈ w.carrier :=
      w.mp_thm (w.closed _ (.thm (.nec x (.bot_neg p₀)))) (.axExt hax topF)
    rcases exists_canonClassicalRel_of_not_box w x (fun hbb =>
      (w.neg_mem_iff ((ClassicalFormula.bot p₀).box x)).mp (by simpa [topF] using htopDia) hbb)
      with ⟨u, hrel, _⟩; exact ⟨u, hrel⟩
  | ipa s x =>
    intro w u hrelS B hBoxB; by_contra hBn; exact (w.neg_mem_iff (B.box x)).mp
      (w.mp_thm (hStr s hrelS ((u.neg_mem_iff B).mpr hBn)) (.axExt hax B.neg)) hBoxB

/-- Completeness of $\mathsf{K_m}(\Sigma, \mathcal{A})$ with respect to classical Kripke
$(\Sigma, \mathcal{A})$-models. -/
theorem kmThm_of_classicalValid {A : ClassicalFormula P α}
    (h : ClassicalValid 𝒜 A) : KmThm 𝒜 A := by
  let p₀ : P := A.someAtom; by_contra hnot
  rcases exists_classicalMCS p₀ (Γ := insert A.neg ∅)
    (fun hb => hnot (kmDed_empty_iff.mp (kmDed_by_contra p₀ hb))) with ⟨w, hsub⟩
  exact (w.neg_mem_iff A).mp (hsub (Set.mem_insert A.neg ∅)) ((classicalForces_canon_iff w A).mp
    (h (ClassicalMCS P α 𝒜 p₀) (canonClassicalModel 𝒜 p₀) (canonClassicalModel_isExt 𝒜 p₀) w))

/-- Soundness and completeness of $\mathsf{K_m}(\Sigma, \mathcal{A})$ with respect to classical
$(\Sigma, \mathcal{A})$-validity. -/
theorem kmThm_iff_classicalValid {A : ClassicalFormula P α} : KmThm 𝒜 A ↔ ClassicalValid 𝒜 A :=
  ⟨fun h _ M hM => kmThm_sound h M hM, kmThm_of_classicalValid⟩

/-- Soundness and completeness equivalence between Hilbert theoremhood in
$\mathsf{K_m}(\Sigma, \mathcal{A})$ and empty-antecedent derivability in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem kmThm_iff_ccalcDeriv {L : Type*} [Infinite L] (w : L) {A : ClassicalFormula P α} :
    KmThm 𝒜 A ↔ CCalcDeriv 𝒜 ⟨0, {⟨w, A⟩}⟩ := by
  refine ⟨ccalcDeriv_of_kmThm w, fun hd => kmThm_of_classicalValid fun W M hM v => ?_⟩
  rcases ccalcDeriv_sound M hM hd (fun _ => v) (fun _ hr => nomatch hr) with ⟨lf, hmem, hf⟩
  rcases Multiset.mem_singleton.mp hmem with rfl; exact hf
end CanonicalCompleteness
end Papers.arxiv_2210_17139
