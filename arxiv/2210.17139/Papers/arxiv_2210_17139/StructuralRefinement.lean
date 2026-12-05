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

public import Papers.arxiv_2210_17139.LabeledCompleteness

/-!
# Structural Refinement and Equivalence of Refined Labeled Calculi

This module formalizes Section 4 (structural rule permutations, proof transformation between
$\mathbf{L}_\Sigma(\mathcal{A})$ and the refined labeled calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$, soundness and completeness of
$\mathbf{L}^*_\Sigma(\mathcal{A})$, and admissibility and invertibility properties of
$\mathbf{L}^*_\Sigma(\mathcal{A})$) of Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar
Logics via Structural Refinement"* (`arXiv:2210.17139v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.hasPropPath_of_ipa`,
  `Papers.arxiv_2210_17139.lrcalc_perm_ipaR_propDia`,
  `Papers.arxiv_2210_17139.lrcalc_perm_ipaR_propBox`: Propagation-path replacement and upward
  permutation of $(i^s_y)$ above $(p_{\langle x \rangle})$ and $(p_{[x]})$.
* `Papers.arxiv_2210_17139.rcalc_convR_hp_admiss`,
  `Papers.arxiv_2210_17139.rcalc_ipaR_hp_admiss`: Height-preserving admissibility of $(c_y)$ and
  $(i^s_y)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.example2_permutation`: Concrete derivation transformation eliminating
  $(i^{\overline{y} z}_x)$ and $(c_y)$ in favor of a structural-rule-free $(p_{\langle x \rangle})$
  proof.
* `Papers.arxiv_2210_17139.rcalc_of_lcalcAt`, `Papers.arxiv_2210_17139.rcalc_of_lcalc`:
  Height-preserving proof transformation from $\mathbf{L}_\Sigma(\mathcal{A})$ to
  $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.lcalc_delete_relAtom`, `Papers.arxiv_2210_17139.lcalc_of_rcalc`,
  `Papers.arxiv_2210_17139.rcalc_iff_lcalc`: Relational-atom deletion in
  $\mathbf{L}_\Sigma(\mathcal{A})$ and deductive equivalence between
  $\mathbf{L}^*_\Sigma(\mathcal{A})$ and $\mathbf{L}_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.rcalc_complete`, `Papers.arxiv_2210_17139.rcalc_empty_iff_valid`:
  Completeness and empty-antecedent soundness-completeness equivalence for
  $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.rcalc_botR_admiss`, `Papers.arxiv_2210_17139.rcalc_subst_admiss`,
  `Papers.arxiv_2210_17139.rcalc_wk_admiss`, `Papers.arxiv_2210_17139.rcalc_ctrRel_admiss`,
  `Papers.arxiv_2210_17139.rcalc_ctrForm_admiss`, `Papers.arxiv_2210_17139.rcalc_cut_admiss`,
  `Papers.arxiv_2210_17139.rcalc_cut_same`, `Papers.arxiv_2210_17139.rcalc_orL_invert`,
  `Papers.arxiv_2210_17139.rcalc_andL_invert`, `Papers.arxiv_2210_17139.rcalc_diaL_invert`,
  `Papers.arxiv_2210_17139.rcalc_propBox_invert`,
  `Papers.arxiv_2210_17139.rcalc_impL_right_invert`: Structural admissibility, cut admissibility,
  and rule invertibility in $\mathbf{L}^*_\Sigma(\mathcal{A})$.

## Source correspondence

* `lem:permutation-1` (`body-4.tex:121-150`) -> `hasPropPath_of_ipa`, `lrcalc_perm_ipaR_propDia`
* `lem:permutation-2` (`body-4.tex:155-175`) -> `lrcalc_perm_ipaR_propBox`
* `lem:permutation-3` (`body-4.tex:178-208`) -> `rcalc_convR_hp_admiss`, `rcalc_ipaR_hp_admiss`
* `ex:permutation` (`body-4.tex:213-306`) -> `example2_permutation`
* `thm:calc-to-rcalc` (`body-4.tex:312-323`) -> `rcalc_of_lcalcAt`, `rcalc_of_lcalc`
* `lem:deleting-rel-atoms` (`body-4.tex:327-337`) -> `lcalc_delete_relAtom`
* `thm:rcalc-to-calc` (`body-4.tex:340-370`) -> `lcalc_of_rcalc`, `rcalc_iff_lcalc`
* `thm:ikal-sound-complete` (`body-4.tex:373-388`) -> `rcalcDeriv_sound_of_isRelForest` (imported
  from `Papers.arxiv_2210_17139.LabeledSoundness`), `rcalc_complete`, `rcalc_empty_iff_valid`
* `cor:properties-rcalc` (`body-4.tex:391-405`) -> `rcalc_botR_admiss`, `rcalc_subst_admiss`,
  `rcalc_wk_admiss`, `rcalc_ctrRel_admiss`, `rcalc_ctrForm_admiss`, `rcalc_cut_admiss`,
  `rcalc_cut_same`, `rcalc_orL_invert`, `rcalc_andL_invert`, `rcalc_diaL_invert`,
  `rcalc_propBox_invert`, `rcalc_impL_right_invert`

## Formalization Notes

In `thm:ikal-sound-complete` (`body-4.tex:376`), unrestricted sequent soundness on cyclic
relational multisets $\mathcal{R}$ fails for $(\supset_r)$, as witnessed by
`cyclic_sequent_counterexample` in `Papers.arxiv_2210_17139.LabeledSoundness` (see
`README.md#formalization-notes`). Soundness holds for all relational forests `IsRelForest R`
(`rcalcDeriv_sound_of_isRelForest`), including empty relational backgrounds $\mathcal{R} = 0$
(`rcalc_empty_iff_valid`).
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Propagation Graph and Path Structural Helpers -/

private theorem propGraph_edges_conv {L α : Type*} {R : Multiset (RelAtom L α)}
    {a b : L} {c : ModalChar α} (he : (a, c, b) ∈ (propGraph R).edges) :
    (b, c.conv, a) ∈ (propGraph R).edges := by
  rcases he with ⟨r, hr, h1 | h2⟩
  · cases h1
    exact ⟨r, hr, Or.inr rfl⟩
  · cases h2
    exact ⟨r, hr, Or.inl (by simp)⟩

private theorem propPath_inGraph_conv {L α : Type*} {R : Multiset (RelAtom L α)}
    {a b : L} {π : PropPath L α a b} (hπ : π.InGraph (propGraph R)) :
    π.conv.InGraph (propGraph R) := by
  induction π with
  | emp _ => trivial
  | step c π ih =>
    exact (ih hπ.2).append ⟨propGraph_edges_conv hπ.1, trivial⟩

private theorem propPath_inGraph_mono {L α : Type*} {R R' : Multiset (RelAtom L α)}
    (hsub : ∀ r ∈ R, r ∈ R') {a b : L} {π : PropPath L α a b}
    (hπ : π.InGraph (propGraph R)) : π.InGraph (propGraph R') := by
  induction π with
  | emp _ => trivial
  | step c π ih =>
    rcases hπ with ⟨⟨r, hr, hre⟩, hπ'⟩
    exact ⟨⟨r, hsub r hr, hre⟩, ih hπ'⟩

private theorem propPath_of_relChain {L α : Type*} {s : List (ModalChar α)}
    {w₀ u₀ : L} {R_s R : Multiset (RelAtom L α)}
    (hchain : RelChain s w₀ u₀ R_s) (hsub : ∀ r ∈ R_s, r ∈ R) :
    ∃ π : PropPath L α w₀ u₀, π.InGraph (propGraph R) ∧ π.toStr = s := by
  induction hchain with
  | nil z => exact ⟨.emp z, trivial, rfl⟩
  | @cons x s' a m b Q _ ih =>
    rcases ih (fun r hr => hsub r (Multiset.mem_cons_of_mem hr)) with ⟨π, hπG, hπS⟩
    have hmem : RelAtom.mk a x m ∈ R := hsub _ (Multiset.mem_cons_self _ _)
    exact ⟨.step x π, ⟨⟨⟨a, x, m⟩, hmem, Or.inl rfl⟩, hπG⟩, by simp [hπS]⟩

private theorem propPath_split_append {L α : Type*} {G : PropGraph L α} :
    ∀ (s₁ s₂ : List (ModalChar α)) {a b : L} (π : PropPath L α a b),
      π.InGraph G → π.toStr = s₁ ++ s₂ →
      ∃ (m : L) (π₁ : PropPath L α a m) (π₂ : PropPath L α m b),
        π₁.InGraph G ∧ π₁.toStr = s₁ ∧ π₂.InGraph G ∧ π₂.toStr = s₂ := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ a b π hπG hπS
    exact ⟨a, .emp a, π, trivial, rfl, hπG, by simpa using hπS⟩
  | cons c s₁ ih =>
    intro s₂ a b π hπG hπS
    cases π with
    | emp _ => simp at hπS
    | @step _ m₁ _ c' π' =>
      simp only [PropPath.toStr_step, List.cons_append, List.cons.injEq] at hπS
      rcases hπS with ⟨rfl, hπ'S⟩
      rcases ih s₂ π' hπG.2 hπ'S with ⟨m, π₁, π₂, h₁G, h₁S, h₂G, h₂S⟩
      exact ⟨m, .step c' π₁, π₂, ⟨hπG.1, h₁G⟩, by simp [h₁S], h₂G, h₂S⟩

/-! ### Rule Permutations and Structural Rule Admissibility in $\mathbf{L}^*_\Sigma(\mathcal{A})$ -/

/-- Propagation-path replacement under an intuitionistic path axiom $(I^s_y) \in \mathcal{A}$:
if $w_0 R_s u_0$ occurs in $\mathcal{R}$ and a grammar-recognized propagation path from $z$ to $v$
for $x$ exists in $PG(\mathcal{R}, w_0 R_y u_0)$, then such a propagation path already exists in
$PG(\mathcal{R})$. -/
theorem hasPropPath_of_ipa {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R R_s : Multiset (RelAtom L α)} {s : List (ModalChar α)} {x y : ModalChar α}
    {w₀ u₀ z v : L}
    (hipa : AxiomSchema.ipa s y ∈ 𝒜) (hchain : RelChain s w₀ u₀ R_s)
    (hsub : ∀ r ∈ R_s, r ∈ R)
    (hpath : HasPropPath 𝒜 (⟨w₀, y, u₀⟩ ::ₘ R) x z v) :
    HasPropPath 𝒜 R x z v := by
  rcases propPath_of_relChain hchain hsub with ⟨π_fwd, hfwdG, hfwdS⟩
  have hbwdG : π_fwd.conv.InGraph (propGraph R) := propPath_inGraph_conv hfwdG
  have hbwdS : π_fwd.conv.toStr = strConv s := by simp [hfwdS]
  have hrule_fwd : GrammarDerives 𝒜 [y] s :=
    .single (OneStepDerives.of_rule (Or.inl hipa))
  have hrule_bwd : GrammarDerives 𝒜 [y.conv] (strConv s) :=
    .single (OneStepDerives.of_rule (mem_grammar_conv_iff.mpr (Or.inl hipa)))
  have hrepl : ∀ {a b : L} (p : PropPath L α a b),
      p.InGraph (propGraph (⟨w₀, y, u₀⟩ ::ₘ R)) →
      ∃ p' : PropPath L α a b, p'.InGraph (propGraph R) ∧ GrammarDerives 𝒜 p.toStr p'.toStr := by
    intro a b p hpG
    induction p with
    | emp a => exact ⟨.emp a, trivial, .refl⟩
    | @step a m b c p ih =>
      rcases hpG with ⟨he, hp'⟩
      rcases ih hp' with ⟨q', hq'G, hq'D⟩
      simp only [propGraph_cons, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with (he1 | he2) | heR
      · rcases Prod.mk.inj he1 with ⟨rfl, hcm⟩
        rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
        refine ⟨π_fwd.append q', hfwdG.append hq'G, ?_⟩
        rw [PropPath.toStr_step, PropPath.toStr_append, hfwdS, ← List.singleton_append]
        exact hrule_fwd.append hq'D
      · rcases Prod.mk.inj he2 with ⟨rfl, hcm⟩
        rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
        refine ⟨π_fwd.conv.append q', hbwdG.append hq'G, ?_⟩
        rw [PropPath.toStr_step, PropPath.toStr_append, hbwdS, ← List.singleton_append]
        exact hrule_bwd.append hq'D
      · refine ⟨.step c q', ⟨heR, hq'G⟩, ?_⟩
        rw [PropPath.toStr_step, PropPath.toStr_step,
          ← List.singleton_append, ← List.singleton_append]
        exact hq'D.append_left [c]
  rcases hpath with ⟨π, hπG, hπL⟩
  rcases hrepl π hπG with ⟨π', hπ'G, hπ'D⟩
  exact ⟨π', hπ'G, Relation.ReflTransGen.trans hπL hπ'D⟩

/-- Permutation of the intuitionistic path structural rule $(i^s_y)$ above the diamond propagation
rule $(p_{\langle x \rangle})$ in
$\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem lrcalc_perm_ipaR_propDia {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R R_s : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {s : List (ModalChar α)} {x y : ModalChar α} {w₀ u₀ z v : L} {A : Formula P α}
    (hipa : AxiomSchema.ipa s y ∈ 𝒜) (hchain : RelChain s w₀ u₀ R_s)
    (hsub : ∀ r ∈ R_s, r ∈ R)
    (hpath : HasPropPath 𝒜 (⟨w₀, y, u₀⟩ ::ₘ R) x z v)
    (hd : LRCalcDerivAt 𝒜 h ⟨⟨w₀, y, u₀⟩ ::ₘ R, Γ, v, A⟩) :
    HasPropPath 𝒜 R x z v ∧
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩ ∧
      LRCalcDerivAt 𝒜 (h + 2) ⟨R, Γ, z, A.dia x⟩ := by
  have hpath' := hasPropPath_of_ipa hipa hchain hsub hpath
  have hd_ipa : LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩ := .ipaR hipa hchain hsub hd
  exact ⟨hpath', hd_ipa, .propDia hpath' hd_ipa⟩

/-- Permutation of the intuitionistic path structural rule $(i^s_y)$ above the box propagation rule
$(p_{[x]})$ in $\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem lrcalc_perm_ipaR_propBox {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R R_s : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {s : List (ModalChar α)} {x y : ModalChar α} {w₀ u₀ z v t : L} {A B : Formula P α}
    (hipa : AxiomSchema.ipa s y ∈ 𝒜) (hchain : RelChain s w₀ u₀ R_s)
    (hsub : ∀ r ∈ R_s, r ∈ R)
    (hpath : HasPropPath 𝒜 (⟨w₀, y, u₀⟩ ::ₘ R) x z v)
    (hd : LRCalcDerivAt 𝒜 h ⟨⟨w₀, y, u₀⟩ ::ₘ R, ⟨z, A.box x⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ, t, B⟩) :
    HasPropPath 𝒜 R x z v ∧
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨z, A.box x⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ, t, B⟩ ∧
      LRCalcDerivAt 𝒜 (h + 2) ⟨R, ⟨z, A.box x⟩ ::ₘ Γ, t, B⟩ := by
  have hpath' := hasPropPath_of_ipa hipa hchain hsub hpath
  have hd_ipa : LRCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨z, A.box x⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ, t, B⟩ :=
    .ipaR hipa hchain hsub hd
  exact ⟨hpath', hd_ipa, .propBox hpath' hd_ipa⟩

private theorem labels_cons_rel_subset {L P α : Type*} (r₀ : RelAtom L α)
    (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
    (z : L) (A : Formula P α) :
    (LabeledSequent.mk R Γ z A).labels ⊆ (LabeledSequent.mk (r₀ ::ₘ R) Γ z A).labels := by
  rintro a ((⟨r, hr, hrt⟩ | hl) | hl)
  · exact Or.inl (Or.inl ⟨r, Multiset.mem_cons_of_mem hr, hrt⟩)
  · exact Or.inl (Or.inr hl)
  · exact Or.inr hl

private theorem rcalc_elim_relAtom_aux {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (r₀ : RelAtom L α) (R₀ : Multiset (RelAtom L α))
    (helim : ∀ {R : Multiset (RelAtom L α)} {x : ModalChar α} {a b : L},
      (∀ r ∈ R₀, r ∈ R) → HasPropPath 𝒜 (r₀ ::ₘ R) x a b → HasPropPath 𝒜 R x a b)
    {h : ℕ} {Λ : LabeledSequent L P α} (hd : RCalcDerivAt 𝒜 h Λ) :
    ∀ {R : Multiset (RelAtom L α)}, Λ.rels = r₀ ::ₘ R → (∀ r ∈ R₀, r ∈ R) →
      RCalcDerivLe 𝒜 h ⟨R, Λ.ctx, Λ.conclLabel, Λ.conclForm⟩ := by
  induction hd with
  | id _ _ _ _ => intro R _ _; exact ⟨0, Nat.zero_le _, .id R _ _ _⟩
  | botL _ _ _ _ _ => intro R _ _; exact ⟨0, Nat.zero_le _, .botL R _ _ _ _⟩
  | @serD _ R₁ Γ w₁ u₁ z x A hser hfresh _ ih =>
    rintro R rfl hsub
    have hlbl := labels_cons_rel_subset r₀ R Γ z A
    rcases ih (Multiset.cons_swap _ _ _) (fun r hr => Multiset.mem_cons_of_mem (hsub r hr)) with
      ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser (fun hl => hfresh (hlbl hl)) dk⟩
  | orL _ _ ih₁ ih₂ =>
    rintro R rfl hsub
    rcases ih₁ rfl hsub with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ rfl hsub with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
  | orR₁ A₂ _ ih =>
    rintro R rfl hsub
    exact let ⟨k, hk, dk⟩ := ih rfl hsub; ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
  | orR₂ A₁ _ ih =>
    rintro R rfl hsub
    exact let ⟨k, hk, dk⟩ := ih rfl hsub; ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
  | andL _ ih =>
    rintro R rfl hsub
    exact let ⟨k, hk, dk⟩ := ih rfl hsub; ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
  | andR _ _ ih₁ ih₂ =>
    rintro R rfl hsub
    rcases ih₁ rfl hsub with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ rfl hsub with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
  | impL _ _ ih₁ ih₂ =>
    rintro R rfl hsub
    rcases ih₁ rfl hsub with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ rfl hsub with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
  | impR _ ih =>
    rintro R rfl hsub
    exact let ⟨k, hk, dk⟩ := ih rfl hsub; ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
  | @diaL _ R₁ Γ w₁ u₁ z x A B hfresh _ ih =>
    rintro R rfl hsub
    have hlbl := labels_cons_rel_subset r₀ R (⟨w₁, A.dia x⟩ ::ₘ Γ) z B
    rcases ih (Multiset.cons_swap _ _ _) (fun r hr => Multiset.mem_cons_of_mem (hsub r hr)) with
      ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .diaL (fun hl => hfresh (hlbl hl)) dk⟩
  | @boxR _ R₁ Γ z u₁ x A hfresh _ ih =>
    rintro R rfl hsub
    have hlbl := labels_cons_rel_subset r₀ R Γ z (A.box x)
    rcases ih (Multiset.cons_swap _ _ _) (fun r hr => Multiset.mem_cons_of_mem (hsub r hr)) with
      ⟨k, hk, dk⟩
    exact ⟨k + 1, Nat.succ_le_succ hk, .boxR (fun hl => hfresh (hlbl hl)) dk⟩
  | propDia hpath _ ih =>
    rintro R rfl hsub
    exact let ⟨k, hk, dk⟩ := ih rfl hsub
      ⟨k + 1, Nat.succ_le_succ hk, .propDia (helim hsub hpath) dk⟩
  | propBox hpath _ ih =>
    rintro R rfl hsub
    exact let ⟨k, hk, dk⟩ := ih rfl hsub
      ⟨k + 1, Nat.succ_le_succ hk, .propBox (helim hsub hpath) dk⟩

/-- Height-preserving admissibility of the converse structural rule $(c_y)$ in the refined labeled
calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_convR_hp_admiss {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ z : L} {y : ModalChar α} {A : Formula P α}
    (hd : RCalcDerivAt 𝒜 h ⟨⟨u₀, y.conv, w₀⟩ ::ₘ ⟨w₀, y, u₀⟩ ::ₘ R, Γ, z, A⟩) :
    RCalcDerivLe 𝒜 h ⟨⟨w₀, y, u₀⟩ ::ₘ R, Γ, z, A⟩ := by
  refine rcalc_elim_relAtom_aux ⟨u₀, y.conv, w₀⟩ {⟨w₀, y, u₀⟩} ?_ hd rfl ?_
  · rintro R' x a b hmem ⟨π, hπG, hπL⟩
    classical
    rcases Multiset.exists_cons_of_mem (hmem _ (Multiset.mem_singleton_self _)) with ⟨Q, rfl⟩
    rw [propGraph_conv_cons_eq] at hπG
    exact ⟨π, hπG, hπL⟩
  · intro r hr
    rw [Multiset.mem_singleton.mp hr]
    exact Multiset.mem_cons_self _ _

/-- Height-preserving admissibility of the intuitionistic path structural rule $(i^s_y)$ in the
refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_ipaR_hp_admiss {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R R_s : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {s : List (ModalChar α)} {y : ModalChar α} {w₀ u₀ z : L} {A : Formula P α}
    (hipa : AxiomSchema.ipa s y ∈ 𝒜) (hchain : RelChain s w₀ u₀ R_s)
    (hsub : ∀ r ∈ R_s, r ∈ R)
    (hd : RCalcDerivAt 𝒜 h ⟨⟨w₀, y, u₀⟩ ::ₘ R, Γ, z, A⟩) :
    RCalcDerivLe 𝒜 h ⟨R, Γ, z, A⟩ :=
  rcalc_elim_relAtom_aux ⟨w₀, y, u₀⟩ R_s
    (fun hsub' hpath => hasPropPath_of_ipa hipa hchain hsub' hpath) hd rfl hsub

/-- Concrete derivation transformation illustrating upward permutation and elimination of $(i^s_x)$
and $(c_y)$ on $\mathcal{R}_3 = \{w_0 R_z v_0, w_0 R_y u_0\}$ under
$\mathcal{A} = \{(I^{\overline{y} z}_x)\}$: the sequent
$\mathcal{R}_3, v_0 : p \vdash u_0 : \langle x \rangle p$ admits both the height-$3$ derivation
using $(c_y)$, $(i^{\overline{y} z}_x)$, $(p_{\langle x \rangle})$, and $(\mathrm{id})$ in
$\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$ and the height-$1$
structural-rule-free derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ via the propagation path
$u_0, \overline{y}, w_0, z, v_0$. -/
theorem example2_permutation {L P α : Type*} (w₀ u₀ v₀ : L) (x y z : ModalChar α) (p : P) :
    let 𝒜 : Set (AxiomSchema α) := {AxiomSchema.ipa [y.conv, z] x}
    let R₃ : Multiset (RelAtom L α) := {⟨w₀, z, v₀⟩, ⟨w₀, y, u₀⟩}
    let Λ : LabeledSequent L P α := ⟨R₃, {⟨v₀, .atom p⟩}, u₀, (Formula.atom p).dia x⟩
    HasPropPath 𝒜 R₃ x u₀ v₀ ∧ LRCalcDerivAt 𝒜 3 Λ ∧ RCalcDerivAt 𝒜 1 Λ := by
  intro 𝒜 R₃ Λ
  have hpath₃ : HasPropPath 𝒜 R₃ x u₀ v₀ := by
    refine ⟨.step (v := w₀) y.conv (.step (v := v₀) z (.emp v₀)), ⟨?_, ?_, trivial⟩, ?_⟩
    · simp [R₃]
    · simp [R₃]
    · exact .single (OneStepDerives.of_rule (Or.inl (Set.mem_singleton _)))
  refine ⟨hpath₃, ?_, .propDia hpath₃ (.id R₃ 0 v₀ p)⟩
  have hR₃_eq : R₃ = ⟨w₀, y, u₀⟩ ::ₘ {⟨w₀, z, v₀⟩} := Multiset.pair_comm _ _
  change LRCalcDerivAt 𝒜 3 ⟨R₃, ⟨v₀, .atom p⟩ ::ₘ 0, u₀, (Formula.atom p).dia x⟩
  rw [hR₃_eq]
  refine .convR ?_
  have hchain : RelChain [y.conv, z] u₀ v₀ (⟨u₀, y.conv, w₀⟩ ::ₘ ⟨w₀, z, v₀⟩ ::ₘ 0) :=
    .cons (.cons (.nil v₀))
  have hsub : ∀ r ∈ (⟨u₀, y.conv, w₀⟩ ::ₘ ⟨w₀, z, v₀⟩ ::ₘ 0 : Multiset (RelAtom L α)),
      r ∈ ⟨u₀, y.conv, w₀⟩ ::ₘ ⟨w₀, y, u₀⟩ ::ₘ ({⟨w₀, z, v₀⟩} : Multiset (RelAtom L α)) := by
    intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hr
    · exact Multiset.mem_cons_self _ _
    · rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
      · cases hr
  exact .ipaR (Set.mem_singleton _) hchain hsub
    (.propDia (hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)) (.id _ 0 v₀ p))

/-! ### Proof Transformation from $\mathbf{L}_\Sigma(\mathcal{A})$ to
$\mathbf{L}^*_\Sigma(\mathcal{A})$ -/

/-- Height-preserving structural refinement from $\mathbf{L}_\Sigma(\mathcal{A})$ to
$\mathbf{L}^*_\Sigma(\mathcal{A})$: every derivation of height $h$ in
$\mathbf{L}_\Sigma(\mathcal{A})$ transforms into a derivation of height at most $h$ in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_of_lcalcAt {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {Λ : LabeledSequent L P α} (hd : LCalcDerivAt 𝒜 h Λ) :
    RCalcDerivLe 𝒜 h Λ := by
  induction hd with
  | id R Γ w₀ p => exact ⟨0, Nat.zero_le _, .id R Γ w₀ p⟩
  | botL R Γ w₀ u₀ A => exact ⟨0, Nat.zero_le _, .botL R Γ w₀ u₀ A⟩
  | serD hser hfresh _ ih =>
    exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .serD hser hfresh dk⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .orL dk₁ dk₂⟩
  | orR₁ A₂ _ ih => exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
  | orR₂ A₁ _ ih => exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
  | andL _ ih => exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .andR dk₁ dk₂⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, hk₁, dk₁⟩
    rcases ih₂ with ⟨k₂, hk₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, Nat.succ_le_succ (max_le_max hk₁ hk₂), .impL dk₁ dk₂⟩
  | impR _ ih => exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
  | diaL hfresh _ ih => exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .diaL hfresh dk⟩
  | diaR _ ih =>
    exact let ⟨k, hk, dk⟩ := ih
      ⟨k + 1, Nat.succ_le_succ hk, rcalc_diaR_of_mem (Multiset.mem_cons_self _ _) dk⟩
  | boxR hfresh _ ih => exact let ⟨k, hk, dk⟩ := ih; ⟨k + 1, Nat.succ_le_succ hk, .boxR hfresh dk⟩
  | boxL _ ih =>
    exact let ⟨k, hk, dk⟩ := ih
      ⟨k + 1, Nat.succ_le_succ hk, rcalc_boxL_of_mem (Multiset.mem_cons_self _ _) dk⟩
  | ipaR hipa hchain hsub _ ih =>
    rcases ih with ⟨k, hk, dk⟩
    rcases rcalc_ipaR_hp_admiss hipa hchain hsub dk with ⟨m, hm, dm⟩
    exact ⟨m, hm.trans (Nat.le_succ_of_le hk), dm⟩
  | convR _ ih =>
    rcases ih with ⟨k, hk, dk⟩
    rcases rcalc_convR_hp_admiss dk with ⟨m, hm, dm⟩
    exact ⟨m, hm.trans (Nat.le_succ_of_le hk), dm⟩

/-- Structural refinement from $\mathbf{L}_\Sigma(\mathcal{A})$ to
$\mathbf{L}^*_\Sigma(\mathcal{A})$: every derivation in $\mathbf{L}_\Sigma(\mathcal{A})$ can be
transformed into a derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_of_lcalc {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Λ : LabeledSequent L P α} (hd : LCalcDeriv 𝒜 Λ) :
    RCalcDeriv 𝒜 Λ := by
  rcases hd with ⟨h, hd⟩
  rcases rcalc_of_lcalcAt hd with ⟨k, _, dk⟩
  exact ⟨k, dk⟩

/-! ### Deleting Relational Atoms and Translation from $\mathbf{L}^*_\Sigma(\mathcal{A})$ to
$\mathbf{L}_\Sigma(\mathcal{A})$ -/

private theorem lcalc_wk_rels {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (Q : Multiset (RelAtom L α)) {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {z : L} {A : Formula P α}
    (hd : LCalcDeriv 𝒜 ⟨R, Γ, z, A⟩) :
    LCalcDeriv 𝒜 ⟨Q + R, Γ, z, A⟩ := by
  rcases hd with ⟨h, hd⟩
  rcases lcalc_wk_hp_admiss (R' := Q) (Γ' := 0) hd with ⟨k, _, dk⟩
  rw [add_zero] at dk
  exact ⟨k, dk⟩

private theorem lcalc_with_relChain_of_inGraph {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Multiset (LabeledFormula L P α)} {z : L} {A : Formula P α} :
    ∀ {a b : L} (π : PropPath L α a b) {R : Multiset (RelAtom L α)},
      π.InGraph (propGraph R) →
      (∀ Q : Multiset (RelAtom L α),
        (∃ R_s, RelChain π.toStr a b R_s ∧ ∀ r ∈ R_s, r ∈ Q + R) →
        LCalcDeriv 𝒜 ⟨Q + R, Γ, z, A⟩) →
      LCalcDeriv 𝒜 ⟨R, Γ, z, A⟩ := by
  classical
  intro a b π
  induction π with
  | emp a =>
    intro R _ hk
    simpa using hk 0 ⟨0, .nil a, fun _ hr => nomatch hr⟩
  | @step a m b c π' ih =>
    intro R hπG hk
    rcases hπG with ⟨⟨⟨rsrc, rchar, rtgt⟩, hr₀, h1 | h2⟩, hπ'G⟩
    · dsimp only at h1
      rcases Prod.mk.inj h1 with ⟨rfl, hcm⟩
      rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
      refine ih hπ'G fun Q ⟨R_s', hch', hsub'⟩ => hk Q ⟨⟨a, c, m⟩ ::ₘ R_s', .cons hch', ?_⟩
      intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact Multiset.mem_add.mpr (Or.inr hr₀)
      · exact hsub' r hr
    · dsimp only at h2
      rcases Prod.mk.inj h2 with ⟨rfl, hcm⟩
      rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
      rcases Multiset.exists_cons_of_mem hr₀ with ⟨R₁, rfl⟩
      have hπ'G_ext :
          π'.InGraph (propGraph (⟨a, rchar.conv, m⟩ ::ₘ ⟨m, rchar, a⟩ ::ₘ R₁)) :=
        propPath_inGraph_mono (fun _ hr => Multiset.mem_cons_of_mem hr) hπ'G
      have hd_ext : LCalcDeriv 𝒜
          ⟨⟨a, rchar.conv, m⟩ ::ₘ ⟨m, rchar, a⟩ ::ₘ R₁, Γ, z, A⟩ := by
        refine ih hπ'G_ext fun Q ⟨R_s', hch', hsub'⟩ => ?_
        have hQ_eq :
            Q + (⟨a, rchar.conv, m⟩ ::ₘ ⟨m, rchar, a⟩ ::ₘ R₁) =
              (⟨a, rchar.conv, m⟩ ::ₘ Q) + (⟨m, rchar, a⟩ ::ₘ R₁) := by
          rw [Multiset.add_cons, Multiset.cons_add]
        rw [hQ_eq]
        refine hk (⟨a, rchar.conv, m⟩ ::ₘ Q)
          ⟨⟨a, rchar.conv, m⟩ ::ₘ R_s', .cons hch', ?_⟩
        intro r hr
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
        · simpa only [hQ_eq] using hsub' r hr
      rcases hd_ext with ⟨k, dk⟩
      exact ⟨k + 1, .convR dk⟩

private theorem lcalc_elim_ipa_relAtom {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {c : List (ModalChar α)} {y : ModalChar α} {z₁ z₂ z : L} {A : Formula P α}
    (hipa : AxiomSchema.ipa c y ∈ 𝒜) (π_c : PropPath L α z₁ z₂)
    (hπG : π_c.InGraph (propGraph R)) (hπS : π_c.toStr = c)
    (hd : LCalcDeriv 𝒜 ⟨⟨z₁, y, z₂⟩ ::ₘ R, Γ, z, A⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, z, A⟩ := by
  refine lcalc_with_relChain_of_inGraph π_c hπG fun Q ⟨R_s, hch, hsub⟩ => ?_
  rw [hπS] at hch
  have hd_wk : LCalcDeriv 𝒜 ⟨⟨z₁, y, z₂⟩ ::ₘ (Q + R), Γ, z, A⟩ := by
    simpa only [Multiset.add_cons] using lcalc_wk_rels Q hd
  rcases hd_wk with ⟨k, dk⟩
  exact ⟨k + 1, .ipaR hipa hch hsub dk⟩

private theorem lcalc_elim_rule_relAtom {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {c : List (ModalChar α)} {y : ModalChar α} {z₁ z₂ z : L} {A : Formula P α}
    (hrule : (y, c) ∈ grammar 𝒜) (π_c : PropPath L α z₁ z₂)
    (hπG : π_c.InGraph (propGraph R)) (hπS : π_c.toStr = c)
    (hd : LCalcDeriv 𝒜 ⟨⟨z₁, y, z₂⟩ ::ₘ R, Γ, z, A⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, z, A⟩ := by
  rcases mem_grammar_iff.mp hrule with hipa | hipaConv
  · exact lcalc_elim_ipa_relAtom hipa π_c hπG hπS hd
  · have hd_wk : LCalcDeriv 𝒜 ⟨⟨z₁, y.conv.conv, z₂⟩ ::ₘ ⟨z₂, y.conv, z₁⟩ ::ₘ R, Γ, z, A⟩ := by
      have hw := lcalc_wk_rels {⟨z₂, y.conv, z₁⟩} hd
      simpa only [Multiset.singleton_add, Multiset.cons_swap, ModalChar.conv_conv] using hw
    rcases hd_wk with ⟨k, dk⟩
    have hd_conv : LCalcDeriv 𝒜 ⟨⟨z₂, y.conv, z₁⟩ ::ₘ R, Γ, z, A⟩ := ⟨k + 1, .convR dk⟩
    exact lcalc_elim_ipa_relAtom hipaConv π_c.conv (propPath_inGraph_conv hπG)
      (by simp [hπS]) hd_conv

/-- Deleting a grammar-redundant relational atom in $\mathbf{L}_\Sigma(\mathcal{A})$: if
$\mathcal{R}, u_0 R_x v_0, \Gamma \vdash z : A$ is derivable in $\mathbf{L}_\Sigma(\mathcal{A})$
and $\exists \pi(u_0, v_0) \in PG(\mathcal{R})$ with $s_\pi(u_0, v_0) \in L_{g(\mathcal{A})}(x)$,
then $\mathcal{R}, \Gamma \vdash z : A$ is derivable in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_delete_relAtom {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {u₀ v₀ z : L} {x : ModalChar α} {A : Formula P α}
    (hd : LCalcDeriv 𝒜 ⟨⟨u₀, x, v₀⟩ ::ₘ R, Γ, z, A⟩)
    (hpath : HasPropPath 𝒜 R x u₀ v₀) :
    LCalcDeriv 𝒜 ⟨R, Γ, z, A⟩ := by
  classical
  have hmain : ∀ (n : ℕ) {R₀ : Multiset (RelAtom L α)} {a b : L} {c : ModalChar α}
      (π : PropPath L α a b),
      π.InGraph (propGraph R₀) →
      GrammarDerivesIn 𝒜 n [c] π.toStr →
      LCalcDeriv 𝒜 ⟨⟨a, c, b⟩ ::ₘ R₀, Γ, z, A⟩ →
      LCalcDeriv 𝒜 ⟨R₀, Γ, z, A⟩ := by
    intro n
    induction n with
    | zero =>
      intro R₀ a b c π hπG hn hd₀
      generalize hs : π.toStr = s at hn
      cases hn with
      | zero =>
        cases π with
        | emp _ => simp at hs
        | @step _ m _ c' π' =>
          cases π' with
          | emp _ =>
            simp only [PropPath.toStr_step, PropPath.toStr_emp, List.cons.injEq, and_true] at hs
            subst hs
            rcases hπG.1 with ⟨r₀, hr₀, h1 | h2⟩
            · cases r₀
              cases h1
              rcases Multiset.exists_cons_of_mem hr₀ with ⟨R₁, rfl⟩
              rcases hd₀ with ⟨h, dh⟩
              rcases lcalc_ctrRel_hp_admiss dh with ⟨k, _, dk⟩
              exact ⟨k, dk⟩
            · cases r₀ with
              | mk rsrc rchar rtgt =>
                cases h2
                rcases Multiset.exists_cons_of_mem hr₀ with ⟨R₁, rfl⟩
                rcases hd₀ with ⟨h, dh⟩
                exact ⟨h + 1, .convR dh⟩
          | step _ _ => simp at hs
    | succ m ih =>
      intro R₀ a b c π hπG hn hd₀
      generalize hs : π.toStr = s at hn
      cases hn with
      | succ hm hstep =>
        rcases hstep with ⟨t₀, t₁, y, r_str, hrule, rfl, hs_eq⟩
        have hπ_eq : π.toStr = (t₀ ++ r_str) ++ t₁ := by
          simpa [List.append_assoc] using hs.trans hs_eq
        rcases propPath_split_append (t₀ ++ r_str) t₁ π hπG hπ_eq with
          ⟨z₂, π₀r, π₁, h₀rG, h₀rS, h₁G, h₁S⟩
        rcases propPath_split_append t₀ r_str π₀r h₀rG h₀rS with
          ⟨z₁, π₀, π_c, h₀G, h₀S, hcG, hcS⟩
        let R' : Multiset (RelAtom L α) := ⟨z₁, y, z₂⟩ ::ₘ R₀
        have hd_wk : LCalcDeriv 𝒜 ⟨⟨a, c, b⟩ ::ₘ R', Γ, z, A⟩ := by
          have hw := lcalc_wk_rels {⟨z₁, y, z₂⟩} hd₀
          simpa only [R', Multiset.singleton_add, Multiset.cons_swap] using hw
        let π_mid : PropPath L α a b :=
          π₀.append ((PropPath.step (v := z₂) y (.emp z₂)).append π₁)
        have hmidG : π_mid.InGraph (propGraph R') := by
          have hsubR' : ∀ r ∈ R₀, r ∈ R' := fun _ hr => Multiset.mem_cons_of_mem hr
          have hyG : (PropPath.step (w := z₁) (v := z₂) y (.emp z₂)).InGraph (propGraph R') :=
            ⟨⟨⟨z₁, y, z₂⟩, Multiset.mem_cons_self _ _, Or.inl rfl⟩, trivial⟩
          exact (propPath_inGraph_mono hsubR' h₀G).append
            (hyG.append (propPath_inGraph_mono hsubR' h₁G))
        have hmidS : π_mid.toStr = t₀ ++ [y] ++ t₁ := by
          simp [π_mid, h₀S, h₁S, List.append_assoc]
        have hd_y : LCalcDeriv 𝒜 ⟨R', Γ, z, A⟩ :=
          ih π_mid hmidG (hmidS ▸ hm) hd_wk
        exact lcalc_elim_rule_relAtom hrule π_c hcG hcS hd_y
  rcases hpath with ⟨π, hπG, hπL⟩
  rcases grammarDerives_iff_exists_grammarDerivesIn.mp hπL with ⟨n, hn⟩
  exact hmain n π hπG hn hd

/-- Reverse transformation from $\mathbf{L}^*_\Sigma(\mathcal{A})$ to
$\mathbf{L}_\Sigma(\mathcal{A})$: every derivation in the refined labeled calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$ can be transformed into a derivation in
$\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_of_rcalc {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {Λ : LabeledSequent L P α} (hd : RCalcDeriv 𝒜 Λ) :
    LCalcDeriv 𝒜 Λ := by
  rcases hd with ⟨h, hd⟩
  induction hd with
  | id R Γ w₀ p => exact ⟨0, .id R Γ w₀ p⟩
  | botL R Γ w₀ u₀ A => exact ⟨0, .botL R Γ w₀ u₀ A⟩
  | serD hser hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .serD hser hfresh dk⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, dk₁⟩
    rcases ih₂ with ⟨k₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, .orL dk₁ dk₂⟩
  | orR₁ A₂ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .orR₁ A₂ dk⟩
  | orR₂ A₁ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .orR₂ A₁ dk⟩
  | andL _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .andL dk⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, dk₁⟩
    rcases ih₂ with ⟨k₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, .andR dk₁ dk₂⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, dk₁⟩
    rcases ih₂ with ⟨k₂, dk₂⟩
    exact ⟨max k₁ k₂ + 1, .impL dk₁ dk₂⟩
  | impR _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .impR dk⟩
  | diaL hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .diaL hfresh dk⟩
  | boxR hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .boxR hfresh dk⟩
  | @propDia _ R Γ w₀ u₀ x A hpath _ ih =>
    have hw : LCalcDeriv 𝒜 ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, u₀, A⟩ := by
      simpa using lcalc_wk_rels {⟨w₀, x, u₀⟩} ih
    rcases hw with ⟨k, dk⟩
    exact lcalc_delete_relAtom ⟨k + 1, .diaR dk⟩ hpath
  | @propBox _ R Γ w₀ u₀ v₀ x A B hpath _ ih =>
    have hw : LCalcDeriv 𝒜 ⟨⟨w₀, x, u₀⟩ ::ₘ R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ := by
      simpa using lcalc_wk_rels {⟨w₀, x, u₀⟩} ih
    rcases hw with ⟨k, dk⟩
    exact lcalc_delete_relAtom ⟨k + 1, .boxL dk⟩ hpath

/-- Deductive equivalence between the refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$
and the labeled calculus $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem rcalc_iff_lcalc {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {Λ : LabeledSequent L P α} :
    RCalcDeriv 𝒜 Λ ↔ LCalcDeriv 𝒜 Λ :=
  ⟨lcalc_of_rcalc, rcalc_of_lcalc⟩

/-! ### Soundness, Completeness, Admissibility, and Invertibility for
$\mathbf{L}^*_\Sigma(\mathcal{A})$ -/

/-- Completeness of the refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$: every
$(\Sigma, \mathcal{A})$-valid formula $A$ is derivable as $\vdash w_0 : A$ in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. (Sequent soundness holds on all relational forests via
`rcalcDeriv_sound_of_isRelForest`, while failing on cyclic relational graphs by
`cyclic_sequent_counterexample`.) -/
theorem rcalc_complete {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {w₀ : L} {A : Formula P α} (h : Valid 𝒜 A) :
    RCalcDeriv 𝒜 ⟨0, 0, w₀, A⟩ :=
  rcalc_of_lcalc (lcalc_complete h w₀)

/-- Soundness and completeness of $\mathbf{L}^*_\Sigma(\mathcal{A})$ for empty-antecedent sequents:
$\vdash w_0 : A$ is derivable in $\mathbf{L}^*_\Sigma(\mathcal{A})$ if and only if $A$ is
$(\Sigma, \mathcal{A})$-valid. (General sequent soundness holds for all `IsRelForest R` by
`rcalcDeriv_sound_of_isRelForest`, including `R = 0`, whereas unrestricted soundness on cyclic `R`
is refuted by `cyclic_sequent_counterexample`.) -/
theorem rcalc_empty_iff_valid {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {w₀ : L} {A : Formula P α} :
    RCalcDeriv 𝒜 ⟨0, 0, w₀, A⟩ ↔ Valid 𝒜 A :=
  rcalc_iff_lcalc.trans (lcalc_empty_iff_valid w₀)

/-- Admissibility of $(\bot_r)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_botR_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ : L} {A : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, Γ, w₀, .bot⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, u₀, A⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_botR_hp_admiss (u := u₀) (A := A) dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Admissibility of label substitution $(\mathrm{sub})$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_subst_admiss {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ : LabeledSequent L P α} (u₀ v₀ : L)
    (hd : RCalcDeriv 𝒜 Λ) :
    RCalcDeriv 𝒜 (Λ.subst u₀ v₀) := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_subst_hp_admiss u₀ v₀ dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Admissibility of left weakening $(\mathrm{wk})$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_wk_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R R' : Multiset (RelAtom L α)} {Γ Γ' : Multiset (LabeledFormula L P α)}
    {w₀ : L} {A : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, Γ, w₀, A⟩) :
    RCalcDeriv 𝒜 ⟨R' + R, Γ + Γ', w₀, A⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_wk_hp_admiss (R' := R') (Γ' := Γ') dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Admissibility of relational contraction $(\mathrm{ctr}_1)$ in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_ctrRel_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {r : RelAtom L α} {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {v₀ : L} {A : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨r ::ₘ r ::ₘ R, Γ, v₀, A⟩) :
    RCalcDeriv 𝒜 ⟨r ::ₘ R, Γ, v₀, A⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_ctrRel_hp_admiss dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Admissibility of formula contraction $(\mathrm{ctr}_2)$ in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_ctrForm_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {lf : LabeledFormula L P α}
    {Γ : Multiset (LabeledFormula L P α)} {u₀ : L} {B : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, lf ::ₘ lf ::ₘ Γ, u₀, B⟩) :
    RCalcDeriv 𝒜 ⟨R, lf ::ₘ Γ, u₀, B⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_ctrForm_hp_admiss dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Context-splitting admissibility of $(\mathrm{cut})$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_cut_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ : L} {A B : Formula P α}
    (hd₁ : RCalcDeriv 𝒜 ⟨R₁, Γ₁, w₀, A⟩)
    (hd₂ : RCalcDeriv 𝒜 ⟨R₂, ⟨w₀, A⟩ ::ₘ Γ₂, u₀, B⟩) :
    RCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u₀, B⟩ :=
  rcalc_of_lcalc (lcalc_cut_admiss (lcalc_of_rcalc hd₁) (lcalc_of_rcalc hd₂))

/-- Context-sharing admissibility of $(\mathrm{cut})$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_cut_same {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ : L} {A B : Formula P α}
    (hd₁ : RCalcDeriv 𝒜 ⟨R, Γ, w₀, A⟩)
    (hd₂ : RCalcDeriv 𝒜 ⟨R, ⟨w₀, A⟩ ::ₘ Γ, u₀, B⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, u₀, B⟩ :=
  rcalc_of_lcalc (lcalc_cut_same (lcalc_of_rcalc hd₁) (lcalc_of_rcalc hd₂))

/-- Invertibility of $(\lor_l)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_orL_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ v₀ : L} {A₁ A₂ B : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₁.or A₂⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₁⟩ ::ₘ Γ, v₀, B⟩ ∧
      RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₂⟩ ::ₘ Γ, v₀, B⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_orL_hp_invert dh with ⟨⟨k₁, _, dk₁⟩, ⟨k₂, _, dk₂⟩⟩
  exact ⟨rcalc_of_lcalc ⟨k₁, dk₁⟩, rcalc_of_lcalc ⟨k₂, dk₂⟩⟩

/-- Invertibility of $(\land_l)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_andL_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ v₀ : L} {A₁ A₂ B : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₁.and A₂⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₁⟩ ::ₘ ⟨w₀, A₂⟩ ::ₘ Γ, v₀, B⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_andL_hp_invert dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Invertibility of $(\langle x \rangle_l)$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$ for any fresh
label `u₀`. -/
theorem rcalc_diaL_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
    (hu₀ : u₀ ∉ (LabeledSequent.mk R (⟨w₀, A.dia x⟩ ::ₘ Γ) v₀ B).labels)
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDeriv 𝒜 ⟨⟨w₀, x, u₀⟩ ::ₘ R, ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_diaL_hp_invert hu₀ dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

/-- Invertibility of the box propagation rule $(p_{[x]})$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$
whenever the propagation-path side condition `HasPropPath 𝒜 R x w₀ u₀` holds. -/
theorem rcalc_propBox_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ v₀ : L} {x : ModalChar α} {A C : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, C⟩)
    (hpath : HasPropPath 𝒜 R x w₀ u₀) :
    RCalcDeriv 𝒜 ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, C⟩ := by
  have hw : LCalcDeriv 𝒜 ⟨⟨w₀, x, u₀⟩ ::ₘ R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, C⟩ := by
    simpa using lcalc_wk_rels {⟨w₀, x, u₀⟩} (lcalc_of_rcalc hd)
  rcases hw with ⟨h, dh⟩
  rcases lcalc_boxL_hp_invert dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc (lcalc_delete_relAtom ⟨k, dk⟩ hpath)

/-- Invertibility of $(\supset_l)$ in its right premise in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalc_impL_right_invert {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ v₀ : L} {A₁ A₂ B : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₁.imp A₂⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w₀, A₂⟩ ::ₘ Γ, v₀, B⟩ := by
  rcases lcalc_of_rcalc hd with ⟨h, dh⟩
  rcases lcalc_impL_right_hp_invert dh with ⟨k, _, dk⟩
  exact rcalc_of_lcalc ⟨k, dk⟩

end Papers.arxiv_2210_17139
