module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simona Kašterović and Silvia Ghilezan, "Logic of Combinatory Logic", arXiv:2212.06675,
https://arxiv.org/abs/2212.06675. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_06675.Semantics

import Mathlib.Order.Zorn
import Papers.arxiv_2212_06675.Equational

/-!
# Soundness and Completeness of $LCL$ and Application to Simply Typed Combinatory Logic

Formalization of Section 5 of *Logic of Combinatory Logic* (`arXiv:2212.06675`):
- Section 5.1: Soundness of $LCL$ (Theorem 5.1).
- Section 5.2: Completeness of $LCL$ (Lemma 5.2, Definition 5.3, Theorem 5.4, Remark 5.5,
  Definition 5.6, Lemma 5.7, Definition 5.8, Lemma 5.9, Theorem 5.10, Theorem 5.11, and
  Theorem 5.12).
- Section 5.3: Application to simply typed combinatory logic (Theorem 5.13 soundness of
  $CL_\rightarrow$, incompleteness witness for $CL_\rightarrow$, Theorem 5.14 soundness of
  $CL_\rightarrow^=$, Definition 5.15 and Lemma 5.16 canonical applicative structure
  $\mathcal{M}^\Gamma$, Lemma 5.17 truth lemma for $\mathcal{M}^\Gamma_{\rho^\star}$,
  Theorem 5.18 completeness of $CL_\rightarrow^=$, and Theorem 5.19 conservativity of $LCL$
  over $CL_\rightarrow^=$, together with the counterexample showing conservativity fails for
  unextended $CL_\rightarrow$ as stated verbatim in Theorem 5.19).

## Main declarations

- `Papers.arxiv_2212_06675.lcl_soundness`: Theorem 5.1:
  $T \vdash \alpha \implies T \models \alpha$.
- `Papers.arxiv_2212_06675.isConsistent_insert_or_insert_neg`: Lemma 5.2.
- `Papers.arxiv_2212_06675.IsMaximalConsistent`: Definition 5.3.
- `Papers.arxiv_2212_06675.exists_isMaximalConsistent_superset`: Theorem 5.4:
  Lindenbaum's extension lemma for $LCL$.
- `Papers.arxiv_2212_06675.IsMaximalConsistent.mem_of_proves`: Remark 5.5
  (deductive closure).
- `Papers.arxiv_2212_06675.canonicalStructure`, `Papers.arxiv_2212_06675.canonicalModel`:
  Definitions 5.6 & 5.8 and Lemma 5.7.
- `Papers.arxiv_2212_06675.canonicalModel_satisfies_iff`: Lemma 5.9
  ($\mathcal{M}_{T^\star,\rho^\star} \models \alpha \iff \alpha \in T^\star$).
- `Papers.arxiv_2212_06675.isSatisfiable_of_isConsistent`: Theorem 5.10,
  universe-polymorphic across all model universes `u`.
- `Papers.arxiv_2212_06675.lcl_completeness`: Theorem 5.11:
  $T \models \alpha \implies T \vdash \alpha$, universe-polymorphic across all model
  universes `u`.
- `Papers.arxiv_2212_06675.lcl_proves_iff_semEntails`: Theorem 5.12
  ($T \vdash \alpha \iff T \models \alpha$), universe-polymorphic across all model
  universes `u`.
- `Papers.arxiv_2212_06675.cl_soundness`: Theorem 5.13.
- `Papers.arxiv_2212_06675.cl_incompleteness_witness`: Section 5.3 incompleteness of
  $CL_\rightarrow$ ($\{x : \sigma\} \models \mathsf{K} x y : \sigma$ while
  $\{x : \sigma\} \nvdash_{CL} \mathsf{K} x y : \sigma$).
- `Papers.arxiv_2212_06675.clEq_soundness`: Theorem 5.14 (Soundness of $CL_\rightarrow^=$).
- `Papers.arxiv_2212_06675.clCanonicalStructure`,
  `Papers.arxiv_2212_06675.clCanonicalModel`: Definition 5.15 and Lemma 5.16.
- `Papers.arxiv_2212_06675.clCanonicalModel_satisfies_atom_iff`: Lemma 5.17.
- `Papers.arxiv_2212_06675.clEq_completeness`,
  `Papers.arxiv_2212_06675.clEq_proves_iff_semEntails`: Theorem 5.18,
  universe-polymorphic across all model universes `u`.
- `Papers.arxiv_2212_06675.conservative_extension_clEq`: Repaired Theorem 5.19:
  $\Gamma \vdash M : \sigma \implies \Gamma \vdash_{CL^=} M : \sigma$ (and
  `Papers.arxiv_2212_06675.conservative_extension_clEq_iff`:
  $\Gamma \vdash M : \sigma \iff \Gamma \vdash_{CL^=} M : \sigma$).

## Source correspondence

Corresponds to `main_arxiv.tex` Section 5 (lines 806–1093):
- Theorem 5.1 (lines 819–856): `Papers.arxiv_2212_06675.lcl_soundness`.
- Lemma 5.2 (lines 872–880): `Papers.arxiv_2212_06675.isConsistent_insert_or_insert_neg`.
- Definition 5.3 (lines 883–886): `Papers.arxiv_2212_06675.IsMaximalConsistent`.
- Theorem 5.4 (lines 888–906): `Papers.arxiv_2212_06675.exists_isMaximalConsistent_superset`.
- Remark 5.5 (lines 909–911): `Papers.arxiv_2212_06675.IsMaximalConsistent.mem_of_proves`.
- Definition 5.6 & Lemma 5.7 (lines 915–950): `Papers.arxiv_2212_06675.canonicalStructure`.
- Definition 5.8 & Lemma 5.9 (lines 956–987): `Papers.arxiv_2212_06675.canonicalModel`,
  `Papers.arxiv_2212_06675.canonicalModel_satisfies_iff`.
- Theorem 5.10 (lines 991–995): `Papers.arxiv_2212_06675.isSatisfiable_of_isConsistent`.
- Theorem 5.11 (lines 997–1002): `Papers.arxiv_2212_06675.lcl_completeness`.
- Theorem 5.12 (lines 1004–1006): `Papers.arxiv_2212_06675.lcl_proves_iff_semEntails`.
- Theorem 5.13 (lines 1013–1018): `Papers.arxiv_2212_06675.cl_soundness`.
- Section 5.3 incompleteness of $CL_\rightarrow$ (line 1020):
  `Papers.arxiv_2212_06675.cl_incompleteness_witness`.
- Theorem 5.14 (lines 1035–1040): `Papers.arxiv_2212_06675.clEq_soundness`.
- Definition 5.15 & Lemma 5.16 (lines 1044–1063):
  `Papers.arxiv_2212_06675.clCanonicalStructure`.
- Lemma 5.17 (lines 1065–1075): `Papers.arxiv_2212_06675.clCanonicalModel`,
  `Papers.arxiv_2212_06675.clCanonicalModel_satisfies_atom_iff`.
- Theorem 5.18 (lines 1077–1083): `Papers.arxiv_2212_06675.clEq_completeness`.
- Theorem 5.19 (lines 1087–1092):
  `Papers.arxiv_2212_06675.conservative_extension_clEq`,
  `Papers.arxiv_2212_06675.conservative_extension_clEq_iff`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2212_06675/ErrataWitnesses.lean`
for the statement discrepancy in Theorem 5.19, which writes
$\Gamma \vdash_{CL} M : \sigma$ where the proof invokes Theorem 5.18
(giving $\Gamma \vdash_{CL^=} M : \sigma$).
-/

public section

namespace Papers.arxiv_2212_06675

/-! ### Soundness of $LCL$ -/

/-- Every instance of axiom schemes `(Ax 1)`–`(Ax 8)` is satisfied in every $LCL$-model. -/
theorem axiom_valid.{u} {α : Formula} (h : Axiom α) (ℳ : Model.{u}) : ℳ.Satisfies α := by
  cases h with
  | ax1 σ τ ρ =>
    rw [Model.satisfies_atom, Term.interp_combS]
    exact ℳ.struct.cs_mem σ τ ρ
  | ax2 σ τ =>
    rw [Model.satisfies_atom, Term.interp_combK]
    exact ℳ.struct.ck_mem σ τ
  | ax3 σ =>
    rw [Model.satisfies_atom, Term.interp_combI]
    exact ℳ.struct.ci_mem σ
  | ax4 M N σ τ =>
    simp only [Model.satisfies_imp, Model.satisfies_atom, Term.interp_app]
    exact fun hM hN ↦ ℳ.struct.app_mem hM hN
  | ax5 σ heq =>
    simp only [Model.satisfies_imp, Model.satisfies_atom]
    intro hM
    have hEq := eqEta_soundness ((Term.eqEtaProves_iff_extWeakEq _ _).mpr heq) ℳ.struct ℳ.env
    rwa [← hEq]
  | ax6 α β =>
    simp only [Model.satisfies_imp]
    exact fun hα _ ↦ hα
  | ax7 α β γ =>
    simp only [Model.satisfies_imp]
    exact fun h1 h2 hα ↦ h1 hα (h2 hα)
  | ax8 α β =>
    simp only [Model.satisfies_imp, Model.satisfies_neg]
    intro h1 h2
    by_contra hna
    exact h1 hna (h2 hna)

/-- Soundness of $LCL$: if $T \vdash \alpha$, then $T \models \alpha$. -/
theorem lcl_soundness.{u} {T : Set Formula} {α : Formula} (h : Proves T α) :
    SemEntails.{u} T α := by
  rw [proves_iff] at h
  obtain ⟨d⟩ := h
  rw [semEntails_iff]
  intro ℳ hℳ
  rw [Model.satisfiesSet_iff] at hℳ
  induction d with
  | hyp hmem => exact hℳ _ hmem
  | ax hax => exact axiom_valid hax ℳ
  | mp _ _ ih₁ ih₂ => exact (Model.satisfies_imp ℳ _ _).mp ih₁ ih₂

/-! ### Completeness of $LCL$ -/

/-- If $T$ is a consistent set of formulas, then for any formula $\alpha$, either
$T \cup \{\alpha\}$ is consistent or $T \cup \{\neg \alpha\}$ is consistent. -/
theorem isConsistent_insert_or_insert_neg {T : Set Formula} (hT : IsConsistent T) (α : Formula) :
    IsConsistent (insert α T) ∨ IsConsistent (insert (.neg α) T) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h₁, h₂⟩
  rw [isConsistent_iff_not_proves_bot, Classical.not_not] at h₁ h₂
  have hneg : Proves T (.neg α) := by
    rw [Formula.bot_def] at h₁
    exact proves_neg_of_insert_contradiction (proves_and_left h₁) (proves_and_right h₁)
  have hpos : Proves T α := by
    rw [Formula.bot_def] at h₂
    exact proves_of_insert_neg_contradiction (proves_and_left h₂) (proves_and_right h₂)
  exact (isConsistent_iff_not_proves_bot T).mp hT (proves_of_contradiction hpos hneg Formula.bot)

/-- A set $T$ of $LCL$-formulas is maximal consistent if it is consistent and for every formula
$\alpha$, either $\alpha \in T$ or $\neg \alpha \in T$. -/
def IsMaximalConsistent (T : Set Formula) : Prop :=
  IsConsistent T ∧ ∀ α : Formula, α ∈ T ∨ Formula.neg α ∈ T

/-- Definitional expansion of `IsMaximalConsistent`. -/
lemma isMaximalConsistent_def (T : Set Formula) :
    IsMaximalConsistent T =
      (IsConsistent T ∧ ∀ α : Formula, α ∈ T ∨ Formula.neg α ∈ T) := by rfl

@[simp, grind =]
lemma isMaximalConsistent_iff (T : Set Formula) :
    IsMaximalConsistent T ↔ IsConsistent T ∧ ∀ α : Formula, α ∈ T ∨ Formula.neg α ∈ T := Iff.rfl

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun _ h ↦ nomatch h⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hU₁W haU₁)
      (fun hxL ↦ hU₂W (hLU₂ x hxL))⟩

/-- Lindenbaum's Extension Lemma for $LCL$: every consistent set $T$ can be extended to a
maximal consistent set $T^\star \supseteq T$. -/
theorem exists_isMaximalConsistent_superset {T : Set Formula} (hT : IsConsistent T) :
    ∃ Tstar : Set Formula, T ⊆ Tstar ∧ IsMaximalConsistent Tstar := by
  let S : Set (Set Formula) := {Δ | T ⊆ Δ ∧ IsConsistent Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩
      exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · rw [isConsistent_iff_not_proves_bot]
      intro hbot
      rw [proves_iff] at hbot
      rcases hbot with ⟨d⟩
      rcases exists_mem_chain_of_list_subset_sUnion hch hne d.usedHyps d.usedHyps_subset
        with ⟨U, hU, hLU⟩
      exact (isConsistent_iff_not_proves_bot U).mp (hc hU).2
        ((proves_iff U Formula.bot).mpr ⟨d.restrict hLU⟩)
  rcases zorn_subset_nonempty S hchain T ⟨Set.Subset.rfl, hT⟩ with ⟨Tstar, hTT, hmax⟩
  refine ⟨Tstar, hTT, (isMaximalConsistent_iff Tstar).mpr ⟨hmax.prop.2, fun α ↦ ?_⟩⟩
  rcases isConsistent_insert_or_insert_neg hmax.prop.2 α with hcons | hcons
  · exact Or.inl (hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert α Tstar), hcons⟩
      (Set.subset_insert α Tstar) (Set.mem_insert α Tstar))
  · exact Or.inr (hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert (.neg α) Tstar), hcons⟩
      (Set.subset_insert (.neg α) Tstar) (Set.mem_insert (.neg α) Tstar))

namespace IsMaximalConsistent

/-- Deductive closure of a maximal consistent set: if $T^\star$ is maximal consistent and
$T^\star \vdash \alpha$, then $\alpha \in T^\star$. -/
theorem mem_of_proves {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar) {α : Formula}
    (h : Proves Tstar α) : α ∈ Tstar := by
  rw [isMaximalConsistent_iff] at hM
  rcases hM.2 α with hmem | hneg
  · exact hmem
  · exfalso
    exact (isConsistent_iff_not_proves_bot Tstar).mp hM.1
      (proves_of_contradiction h ((proves_iff _ _).mpr ⟨Deriv.hyp hneg⟩) Formula.bot)

/-- Monotonicity form of deductive closure: if $T \subseteq T^\star$ with $T^\star$ maximal
consistent and $T \vdash \alpha$, then $\alpha \in T^\star$. -/
theorem mem_of_subset_of_proves {T Tstar : Set Formula} (hsub : T ⊆ Tstar)
    (hM : IsMaximalConsistent Tstar) {α : Formula} (h : Proves T α) : α ∈ Tstar :=
  hM.mem_of_proves (h.mono hsub)

/-- In a maximal consistent set $T^\star$, $\neg \alpha \in T^\star \iff \alpha \notin T^\star$. -/
theorem neg_mem_iff {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar) (α : Formula) :
    Formula.neg α ∈ Tstar ↔ α ∉ Tstar := by
  rw [isMaximalConsistent_iff] at hM
  constructor
  · intro hneg hmem
    exact (isConsistent_iff_not_proves_bot Tstar).mp hM.1
      (proves_of_contradiction ((proves_iff _ _).mpr ⟨Deriv.hyp hmem⟩)
        ((proves_iff _ _).mpr ⟨Deriv.hyp hneg⟩) Formula.bot)
  · intro hnot
    exact (hM.2 α).resolve_left hnot

/-- In a maximal consistent set $T^\star$, $(\alpha \Rightarrow \beta) \in T^\star \iff
(\alpha \in T^\star \to \beta \in T^\star)$. -/
theorem imp_mem_iff {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar) (α β : Formula) :
    Formula.imp α β ∈ Tstar ↔ (α ∈ Tstar → β ∈ Tstar) := by
  constructor
  · intro himp hα
    exact hM.mem_of_proves ((proves_iff _ _).mpr ⟨Deriv.mp (Deriv.hyp himp) (Deriv.hyp hα)⟩)
  · intro h
    by_cases hα : α ∈ Tstar
    · exact hM.mem_of_proves
        ((proves_iff _ _).mpr ⟨Deriv.mp (Deriv.ax (.ax6 β α)) (Deriv.hyp (h hα))⟩)
    · have hneg : Formula.neg α ∈ Tstar := (hM.neg_mem_iff α).mpr hα
      exact hM.mem_of_proves (deduction (proves_of_contradiction
        ((proves_iff _ _).mpr ⟨Deriv.hyp (Set.mem_insert α Tstar)⟩)
        ((proves_iff _ _).mpr ⟨Deriv.hyp (Set.mem_insert_of_mem α hneg)⟩) β))

/-- In a maximal consistent set $T^\star$, $(\alpha \wedge \beta) \in T^\star \iff
\alpha \in T^\star \land \beta \in T^\star$. -/
theorem and_mem_iff {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar) (α β : Formula) :
    α.and β ∈ Tstar ↔ α ∈ Tstar ∧ β ∈ Tstar := by
  rw [Formula.and_def, hM.neg_mem_iff, hM.imp_mem_iff, hM.neg_mem_iff]
  tauto

end IsMaximalConsistent

/-- Canonical applicative structure $\mathcal{M}_{T^\star}$ associated to a maximal consistent
set $T^\star$, with $A^\sigma = \{[M] \mid M : \sigma \in T^\star\}$. -/
def canonicalStructure {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar) :
    ApplicativeStructure.{0} :=
  mkQuotApplicativeStructure
    (fun M σ ↦ Formula.atom M σ ∈ Tstar)
    (fun {M N σ τ} h₁ h₂ ↦
      hM.mem_of_proves ((proves_iff _ _).mpr
        ⟨Deriv.mp (Deriv.mp (Deriv.ax (.ax4 M N σ τ)) (Deriv.hyp h₁)) (Deriv.hyp h₂)⟩))
    (fun σ τ ρ ↦ hM.mem_of_proves ((proves_iff _ _).mpr ⟨Deriv.ax (.ax1 σ τ ρ)⟩))
    (fun σ τ ↦ hM.mem_of_proves ((proves_iff _ _).mpr ⟨Deriv.ax (.ax2 σ τ)⟩))
    (fun σ ↦ hM.mem_of_proves ((proves_iff _ _).mpr ⟨Deriv.ax (.ax3 σ)⟩))

/-- Canonical $LCL$-model $\mathcal{M}_{T^\star, \rho^\star} = \langle \mathcal{M}_{T^\star},
\rho^\star \rangle$ for a maximal consistent set $T^\star$. -/
def canonicalModel {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar) : Model.{0} where
  struct := canonicalStructure hM
  env := canonicalEnv

private lemma canonicalModel_satisfies_atom {Tstar : Set Formula}
    (hM : IsMaximalConsistent Tstar) (M : Term) (σ : SimpleType) :
    (canonicalModel hM).Satisfies (.atom M σ) ↔
      M.interp (canonicalEnv : Env (canonicalStructure hM)) ∈ (canonicalStructure hM).A σ := by
  rw [Model.satisfies_atom]
  rfl

/-- Truth Lemma for the canonical $LCL$-model $\mathcal{M}_{T^\star, \rho^\star}$: for every
maximal consistent set $T^\star$ and every formula $\alpha$,
$\mathcal{M}_{T^\star, \rho^\star} \models \alpha$ if and only if $\alpha \in T^\star$. -/
theorem canonicalModel_satisfies_iff {Tstar : Set Formula} (hM : IsMaximalConsistent Tstar)
    (α : Formula) : (canonicalModel hM).Satisfies α ↔ α ∈ Tstar := by
  induction α with
  | atom M σ =>
    rw [canonicalModel_satisfies_atom hM M σ, interp_canonicalEnv]
    exact mem_mkQuotApplicativeStructure_A
      (fun {A B τ} heq hA ↦
        hM.mem_of_proves ((proves_iff _ _).mpr
          ⟨Deriv.mp (Deriv.ax (.ax5 τ ((Term.eqEtaProves_iff_extWeakEq A B).mp heq)))
            (Deriv.hyp hA)⟩))
      M σ
  | neg β ih =>
    rw [Model.satisfies_neg, ih, hM.neg_mem_iff]
  | imp β γ ihβ ihγ =>
    rw [Model.satisfies_imp, ihβ, ihγ, hM.imp_mem_iff]

/-- Model Existence for $LCL$: every consistent set $T$ of $LCL$-formulas is satisfiable in an
$LCL$-model at universe level `u`. -/
theorem isSatisfiable_of_isConsistent.{u} {T : Set Formula} (hT : IsConsistent T) :
    ∃ ℳ : Model.{u}, ℳ.SatisfiesSet T := by
  obtain ⟨Tstar, hsub, hM⟩ := exists_isMaximalConsistent_superset hT
  refine ⟨(canonicalModel hM).ulift.{u}, ?_⟩
  rw [Model.satisfiesSet_ulift_iff, Model.satisfiesSet_iff]
  exact fun α hα ↦ (canonicalModel_satisfies_iff hM α).mpr (hsub hα)

/-- Completeness of $LCL$: if $T \models \alpha$, then $T \vdash \alpha$. -/
theorem lcl_completeness.{u} {T : Set Formula} {α : Formula} (h : SemEntails.{u} T α) :
    Proves T α := by
  by_contra hnot
  have hcons : IsConsistent (insert (.neg α) T) := by
    rw [isConsistent_iff_not_proves_bot]
    intro hbot
    rw [Formula.bot_def] at hbot
    exact hnot (proves_of_insert_neg_contradiction (proves_and_left hbot)
      (proves_and_right hbot))
  obtain ⟨ℳ, hℳ⟩ := isSatisfiable_of_isConsistent.{u} hcons
  rw [Model.satisfiesSet_iff] at hℳ
  have hT : ℳ.SatisfiesSet T :=
    (Model.satisfiesSet_iff ℳ T).mpr fun β hβ ↦ hℳ β (Set.mem_insert_of_mem (.neg α) hβ)
  have hα : ℳ.Satisfies α := (semEntails_iff T α).mp h ℳ hT
  have hneg : ℳ.Satisfies (.neg α) := hℳ (.neg α) (Set.mem_insert (.neg α) T)
  exact (Model.satisfies_neg ℳ α).mp hneg hα

/-- Soundness and completeness equivalence for $LCL$: $T \vdash \alpha$ if and only if
$T \models \alpha$. -/
theorem lcl_proves_iff_semEntails.{u} (T : Set Formula) (α : Formula) :
    Proves T α ↔ SemEntails.{u} T α :=
  ⟨lcl_soundness.{u}, lcl_completeness.{u}⟩

/-! ### Application to Simply Typed Combinatory Logic -/

/-- Soundness of $CL_\rightarrow$: if $\Gamma \vdash_{CL} M : \sigma$, then
$\Gamma \models M : \sigma$. -/
theorem cl_soundness.{u} {Γ : Basis} {M : Term} {σ : SimpleType} (h : CLProves Γ M σ) :
    SemEntails.{u} Γ.toFormulas (.atom M σ) :=
  lcl_soundness.{u} (proves_of_clProves h)

/-- Incompleteness of $CL_\rightarrow$ with respect to $LCL$-semantics: for $y \neq x$,
$\{x : \sigma\} \models \mathsf{K} x y : \sigma$ holds in every $LCL$-model, while
$\{x : \sigma\} \nvdash_{CL} \mathsf{K} x y : \sigma$. -/
theorem cl_incompleteness_witness.{u} {x y : ℕ} (hxy : y ≠ x) (σ : SimpleType) :
    SemEntails.{u} (Basis.singleton x σ).toFormulas
      (.atom ((Term.combK.app (.var x)).app (.var y)) σ) ∧
    ¬ CLProves (Basis.singleton x σ) ((Term.combK.app (.var x)).app (.var y)) σ := by
  refine ⟨?_, not_clProves_combK_var_var_of_singleton hxy σ⟩
  rw [semEntails_iff]
  intro ℳ hℳ
  rw [Model.satisfiesSet_iff] at hℳ
  have hx : ℳ.Satisfies (.atom (.var x) σ) :=
    hℳ _ (Basis.atom_mem_toFormulas (Basis.singleton_apply_self x σ))
  rw [Model.satisfies_atom] at hx ⊢
  have heq : ((Term.combK.app (.var x)).app (.var y)).interp ℳ.env = (Term.var x).interp ℳ.env :=
    eqEta_soundness ((Term.eqEtaProves_def _ _).mpr (Term.EqEtaDeriv.combK (.var x) (.var y)))
      ℳ.struct ℳ.env
  rwa [heq]

/-- Soundness of $CL_\rightarrow^=$: if $\Gamma \vdash_{CL^=} M : \sigma$, then
$\Gamma \models M : \sigma$. -/
theorem clEq_soundness.{u} {Γ : Basis} {M : Term} {σ : SimpleType} (h : CLEqProves Γ M σ) :
    SemEntails.{u} Γ.toFormulas (.atom M σ) :=
  lcl_soundness.{u} (proves_of_clEqProves h)

/-- Canonical applicative structure $\mathcal{M}^\Gamma$ associated to a basis $\Gamma$,
with $A^\sigma = \{[M] \mid \Gamma \vdash_{CL^=} M : \sigma\}$. -/
def clCanonicalStructure (Γ : Basis) : ApplicativeStructure.{0} :=
  mkQuotApplicativeStructure
    (fun M σ ↦ CLEqProves Γ M σ)
    (fun {M N σ τ} h₁ h₂ ↦ by
      rw [clEqProves_def] at h₁ h₂ ⊢
      exact CLEqDeriv.app h₁ h₂)
    (fun σ τ ρ ↦ (clEqProves_def _ _ _).mpr (CLEqDeriv.combS σ τ ρ))
    (fun σ τ ↦ (clEqProves_def _ _ _).mpr (CLEqDeriv.combK σ τ))
    (fun σ ↦ (clEqProves_def _ _ _).mpr (CLEqDeriv.combI σ))

/-- Canonical $LCL$-model $\mathcal{M}^\Gamma_{\rho^\star} = \langle \mathcal{M}^\Gamma,
\rho^\star \rangle$ for a basis $\Gamma$. -/
def clCanonicalModel (Γ : Basis) : Model.{0} where
  struct := clCanonicalStructure Γ
  env := canonicalEnv

private lemma clCanonicalModel_satisfies_atom (Γ : Basis) (M : Term) (σ : SimpleType) :
    (clCanonicalModel Γ).Satisfies (.atom M σ) ↔
      M.interp (canonicalEnv : Env (clCanonicalStructure Γ)) ∈ (clCanonicalStructure Γ).A σ := by
  rw [Model.satisfies_atom]
  rfl

/-- Truth lemma for the basis canonical model:
$\mathcal{M}^\Gamma_{\rho^\star} \models M : \sigma$ if and only if
$\Gamma \vdash_{CL^=} M : \sigma$. -/
theorem clCanonicalModel_satisfies_atom_iff (Γ : Basis) (M : Term) (σ : SimpleType) :
    (clCanonicalModel Γ).Satisfies (.atom M σ) ↔ CLEqProves Γ M σ := by
  rw [clCanonicalModel_satisfies_atom Γ M σ, interp_canonicalEnv]
  exact mem_mkQuotApplicativeStructure_A
    (fun {A B τ} heq hA ↦ by
      rw [clEqProves_def] at hA ⊢
      exact CLEqDeriv.eq hA heq) M σ

/-- Completeness of $CL_\rightarrow^=$: for any basis $\Gamma$, if $\Gamma \models M : \sigma$,
then $\Gamma \vdash_{CL^=} M : \sigma$. -/
theorem clEq_completeness.{u} {Γ : Basis} {M : Term} {σ : SimpleType}
    (h : SemEntails.{u} Γ.toFormulas (.atom M σ)) : CLEqProves Γ M σ := by
  have hmod : (clCanonicalModel Γ).SatisfiesSet Γ.toFormulas := by
    rw [Model.satisfiesSet_iff]
    intro α hα
    rcases (Basis.mem_toFormulas_iff Γ α).mp hα with ⟨x, τ, hx, rfl⟩
    exact (clCanonicalModel_satisfies_atom_iff Γ (.var x) τ).mpr
      ((clEqProves_def _ _ _).mpr (CLEqDeriv.var hx))
  have hmod' : ((clCanonicalModel Γ).ulift.{u}).SatisfiesSet Γ.toFormulas :=
    (Model.satisfiesSet_ulift_iff (clCanonicalModel Γ) Γ.toFormulas).mpr hmod
  have hsat : ((clCanonicalModel Γ).ulift.{u}).Satisfies (.atom M σ) :=
    (semEntails_iff Γ.toFormulas (.atom M σ)).mp h ((clCanonicalModel Γ).ulift.{u}) hmod'
  exact (clCanonicalModel_satisfies_atom_iff Γ M σ).mp
    ((Model.satisfies_ulift_iff (clCanonicalModel Γ) (.atom M σ)).mp hsat)

/-- Soundness and completeness equivalence for $CL_\rightarrow^=$. -/
theorem clEq_proves_iff_semEntails.{u} (Γ : Basis) (M : Term) (σ : SimpleType) :
    CLEqProves Γ M σ ↔ SemEntails.{u} Γ.toFormulas (.atom M σ) :=
  ⟨clEq_soundness.{u}, clEq_completeness.{u}⟩

/-- Conservativity of $LCL$ over $CL_\rightarrow^=$: for every basis $\Gamma$, if
$\Gamma \vdash M : \sigma$ in $LCL$, then $\Gamma \vdash_{CL^=} M : \sigma$. -/
theorem conservative_extension_clEq {Γ : Basis} {M : Term} {σ : SimpleType}
    (h : Proves Γ.toFormulas (.atom M σ)) : CLEqProves Γ M σ :=
  clEq_completeness.{0} (lcl_soundness.{0} h)

/-- Full conservativity equivalence between $LCL$ and $CL_\rightarrow^=$ on atomic type
assignment statements over any basis $\Gamma$. -/
theorem conservative_extension_clEq_iff (Γ : Basis) (M : Term) (σ : SimpleType) :
    Proves Γ.toFormulas (.atom M σ) ↔ CLEqProves Γ M σ :=
  ⟨conservative_extension_clEq, proves_of_clEqProves⟩

end Papers.arxiv_2212_06675
