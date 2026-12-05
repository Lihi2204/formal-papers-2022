module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Pietro Vigiani, "Relevant
   Reasoners in a Classical World", arXiv:2206.03109 (v1), https://arxiv.org/abs/2206.03109.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03109.RelevantTheories

/-!
# Canonicity and Completeness of Bimodal Relevant Logics over `L`-Models

Canonical `L`-frame verification for the seventeen modular frame conditions of `BM.C`, soundness
and completeness (`HilbertL C φ ↔ ValidL C φ`) of modular bimodal relevant logics and named
systems (`BM.C`, `DW.C`, `TW.C`, `T.C`, `E.C`, `R.C`, `RM.C`, and modal extensions), together with
an algebraic sharpness counterexample for `(Rd)` in the absence of double negation `(DN)`.

## Main declarations

- `Papers.«arxiv-2206.03109».hilbertL_er_of_condC`: syntactic admissibility of the rule `(ER)` in
  `HilbertL C` whenever permutation `Condition.condC ∈ C`.
- `Papers.«arxiv-2206.03109».canonicalLFrame_satisfiesCond_of_ne_condRd`: unconditional canonicity
  of all sixteen modular frame conditions `c ≠ Condition.condRd` on `canonicalLFrame C`.
- `Papers.«arxiv-2206.03109».canonicalLFrame_satisfiesCond_condRd`,
  `Papers.«arxiv-2206.03109».canonicalLFrame_satisfiesConds`: canonicity of `Condition.condRd`
  under `Condition.condDN`, and full canonicity of `C` under `.condRd ∈ C → .condDN ∈ C`.
- `Papers.«arxiv-2206.03109».hilbertL_of_validL`,
  `Papers.«arxiv-2206.03109».hilbertL_iff_validL`: completeness and soundness-completeness
  equivalence for `HilbertL C` over `L`-models when `.condRd ∈ C → .condDN ∈ C`, specialized to
  `BM.C`, `DW.C`, `TW.C`, `T.C` (with `DN`), `E.C`, `R.C`, `RM.C`, and modal extensions.
- `Papers.«arxiv-2206.03109».validL_or_neg_of_condRd`,
  `Papers.«arxiv-2206.03109».not_hilbertL_or_neg_condRd`,
  `Papers.«arxiv-2206.03109».not_canonicalLFrame_satisfiesCond_condRd`,
  `Papers.«arxiv-2206.03109».completeness_L_counterexample_condRd_without_condDN`: three-element
  Heyting algebra refutation demonstrating failure of canonicity and completeness for
  `{Condition.condRd}` without `Condition.condDN`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:relevant_modal}`) and Section 5
(`\label{sec: axiomatisation}`) of `arXiv:2206.03109v1`:
- Figure 1 (`main.tex:208–236`) & Section 5 (`main.tex:525–536`): `hilbertL_er_of_condC`,
  `canonicalLFrame_satisfiesCond_of_ne_condRd`, `canonicalLFrame_satisfiesCond_condRd`,
  `canonicalLFrame_satisfiesConds`.
- Named relevant modal logics (`main.tex:239`): `hilbertL_iff_validL_bmC`,
  `hilbertL_iff_validL_dwC`, `hilbertL_iff_validL_twC`, `hilbertL_iff_validL_tCDN`,
  `hilbertL_iff_validL_eC`, `hilbertL_iff_validL_rC`, `hilbertL_iff_validL_rmC`, and
  `condRd_imp_condDN_extR` / `extK` / `extT` / `extD` / `ext4` / `ext5`.
- Theorem 2.8 (`\label{thm:completeness-L-models}`, `main.tex:245–250`): `hilbertL_of_validL`,
  `hilbertL_iff_validL`.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### Canonicity of the Modular Frame Conditions on `canonicalLFrame` -/

section Canonicity

variable {Pr : Type u} [Infinite Pr]

/-- Under the permutation axiom `Condition.condC`, the rule `(ER)` (`φ ⊢_L (φ → ψ) → ψ`) is
admissible in `HilbertL C`. -/
theorem hilbertL_er_of_condC {C : Set Condition} (hC : .condC ∈ C) {φ : Formula Pr}
    (hφ : HilbertL C φ) (ψ : Formula Pr) : HilbertL C (.imp (.imp φ ψ) ψ) := by
  have hc_inst : HilbertL C
      (.imp (.imp (.imp φ ψ) (.imp φ ψ)) (.imp φ (.imp (.imp φ ψ) ψ))) := by
    simpa using HilbertL.us (subst3 (.imp φ ψ) φ ψ) (HilbertL.cond hC condAxiom_condC)
  exact HilbertL.mp (HilbertL.mp hc_inst (hilbertL_imp_refl C (.imp φ ψ))) hφ

private lemma hilbertL_cond_subst3 {C : Set Condition} {c : Condition} {ax : Formula Pr}
    (hc : c ∈ C) (hax : condAxiom (Pr := Pr) c = some ax) (φ ψ χ : Formula Pr) :
    HilbertL C (ax.subst (subst3 φ ψ χ)) :=
  HilbertL.us (subst3 φ ψ χ) (HilbertL.cond hc hax)

private lemma hilbertL_dni {C : Set Condition} (hDN : .condDN ∈ C) (φ : Formula Pr) :
    HilbertL C (.imp φ (.neg (.neg φ))) := by
  have h : HilbertL C (φ.iff (.neg (.neg φ))) := by
    simpa using hilbertL_cond_subst3 hDN condAxiom_condDN φ φ φ
  rw [Formula.iff_def] at h
  exact HilbertL.mp (hilbertL_and_left C _ _) h

private lemma hilbertL_dne {C : Set Condition} (hDN : .condDN ∈ C) (φ : Formula Pr) :
    HilbertL C (.imp (.neg (.neg φ)) φ) := by
  have h : HilbertL C (φ.iff (.neg (.neg φ))) := by
    simpa using hilbertL_cond_subst3 hDN condAxiom_condDN φ φ φ
  rw [Formula.iff_def] at h
  exact HilbertL.mp (hilbertL_and_right C _ _) h

private def stepSet {C : Set Condition} (s t : CanonicalLState Pr C) : Set (Formula Pr) :=
  { χ | ∃ φ ∈ t.carrier, .imp φ χ ∈ s.carrier }

private lemma isTheoryL_stepSet {C : Set Condition} (s t : CanonicalLState Pr C) :
    IsTheoryL C (stepSet s t) := by
  rw [isTheoryL_iff]
  refine ⟨fun {χ₁ χ₂} ⟨φ₁, hφ₁t, h1⟩ ⟨φ₂, hφ₂t, h2⟩ => ?_,
    fun {χ₁ χ₂} ⟨φ, hφt, h1⟩ himp => ?_⟩
  · refine ⟨.and φ₁ φ₂, t.isTheoryL.and_mem hφ₁t hφ₂t, ?_⟩
    have h1' : .imp (.and φ₁ φ₂) χ₁ ∈ s.carrier :=
      s.isTheoryL.imp_closed h1
        (HilbertL.aff (hilbertL_and_left C φ₁ φ₂) (hilbertL_imp_refl C χ₁))
    have h2' : .imp (.and φ₁ φ₂) χ₂ ∈ s.carrier :=
      s.isTheoryL.imp_closed h2
        (HilbertL.aff (hilbertL_and_right C φ₁ φ₂) (hilbertL_imp_refl C χ₂))
    exact s.isTheoryL.imp_closed (s.isTheoryL.and_mem h1' h2')
      (hilbertL_imp_and_distrib C (.and φ₁ φ₂) χ₁ χ₂)
  · exact ⟨φ, hφt, s.isTheoryL.imp_closed h1 (HilbertL.aff (hilbertL_imp_refl C φ) himp)⟩

private lemma canonicalR_of_stepSet_subset {C : Set Condition} {s t x : CanonicalLState Pr C}
    (h : stepSet s t ⊆ x.carrier) : canonicalR s t x :=
  (canonicalR_iff s t x).mpr fun φ _ himp hφ => h ⟨φ, hφ, himp⟩

private def coStepSet {C : Set Condition} (s u : CanonicalLState Pr C) : Set (Formula Pr) :=
  { χ | ∃ ψ ∉ u.carrier, .imp χ ψ ∈ s.carrier }

private lemma or_mem_coStepSet {C : Set Condition} (s u : CanonicalLState Pr C)
    {a b : Formula Pr} (ha : a ∈ coStepSet s u) (hb : b ∈ coStepSet s u) :
    .or a b ∈ coStepSet s u := by
  obtain ⟨ψ₁, hψ₁u, h1⟩ := ha; obtain ⟨ψ₂, hψ₂u, h2⟩ := hb
  refine ⟨.or ψ₁ ψ₂, fun hor => (u.isPrime.or_mem hor).elim hψ₁u hψ₂u, ?_⟩
  have h1' := s.isTheoryL.imp_closed h1
    (HilbertL.aff (hilbertL_imp_refl C a) (hilbertL_or_left C ψ₁ ψ₂))
  have h2' := s.isTheoryL.imp_closed h2
    (HilbertL.aff (hilbertL_imp_refl C b) (hilbertL_or_right C ψ₁ ψ₂))
  exact s.isTheoryL.imp_closed (s.isTheoryL.and_mem h1' h2')
    (hilbertL_or_imp_distrib C a b (.or ψ₁ ψ₂))

private lemma canonicalR_of_disjoint_coStepSet {C : Set Condition}
    {s x u : CanonicalLState Pr C} (h : Disjoint (coStepSet s u) x.carrier) :
    canonicalR s x u := by
  rw [canonicalR_iff]; intro χ ψ himp hχ; by_contra hψ
  exact Set.disjoint_left.mp h ⟨ψ, hψ, himp⟩ hχ

private lemma independentL_of_isTheoryL_orClosed {C : Set Condition}
    {Γ Δ : Set (Formula Pr)} (hΓ : IsTheoryL C Γ)
    (hΔ : ∀ {a b}, a ∈ Δ → b ∈ Δ → .or a b ∈ Δ)
    (hdisj : ∀ δ, δ ∈ Γ → δ ∈ Δ → False) : IndependentL C Γ Δ := by
  rw [independentL_iff]; rintro ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩
  have hdisjMem : ∀ (ψ : Formula Pr) (l : List (Formula Pr)),
      (∀ z ∈ ψ :: l, z ∈ Δ) → Formula.disjList1 ψ l ∈ Δ := by
    intro ψ l; induction l generalizing ψ with
    | nil => exact fun h => h ψ List.mem_cons_self
    | cons γ t ih =>
      exact fun h => hΔ (h ψ List.mem_cons_self)
        (ih γ fun z hz => h z (List.mem_cons_of_mem ψ hz))
  exact hdisj (Formula.disjList1 β l₂)
    (hΓ.imp_closed (hΓ.conjList1_mem h₁) hprov) (hdisjMem β l₂ h₂)

private def impBadSet (A B : Set (Formula Pr)) : Set (Formula Pr) :=
  { δ | ∃ φ ∈ A, ∃ θ ∉ B, δ = .imp φ θ }

private lemma independentL_of_isTheoryL_impBadSet {C : Set Condition}
    {Γ A B : Set (Formula Pr)} (hΓ : IsTheoryL C Γ)
    (hA : ∀ {a b}, a ∈ A → b ∈ A → .and a b ∈ A)
    (hB : ∀ {a b}, .or a b ∈ B → a ∈ B ∨ b ∈ B)
    (hbad : ∀ φ ∈ A, ∀ θ ∉ B, .imp φ θ ∉ Γ) :
    IndependentL C Γ (impBadSet A B) := by
  rw [independentL_iff]; rintro ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩
  have himpRed : ∀ (ψ : Formula Pr) (l : List (Formula Pr)),
      (∀ z ∈ ψ :: l, z ∈ impBadSet A B) →
      ∃ φ ∈ A, ∃ θ ∉ B, HilbertL C (.imp (Formula.disjList1 ψ l) (.imp φ θ)) := by
    intro ψ l; induction l generalizing ψ with
    | nil =>
      intro h; obtain ⟨φ, hφA, θ, hθB, rfl⟩ := h ψ List.mem_cons_self
      exact ⟨φ, hφA, θ, hθB, hilbertL_imp_refl C (.imp φ θ)⟩
    | cons γ t ih =>
      intro h; obtain ⟨φ₁, hφ₁A, θ₁, hθ₁B, rfl⟩ := h ψ List.mem_cons_self
      obtain ⟨φ₂, hφ₂A, θ₂, hθ₂B, hih⟩ := ih γ fun z hz => h z (List.mem_cons_of_mem _ hz)
      refine ⟨.and φ₁ φ₂, hA hφ₁A hφ₂A, .or θ₁ θ₂, fun hor => (hB hor).elim hθ₁B hθ₂B, ?_⟩
      exact hilbertL_or_imp
        (HilbertL.aff (hilbertL_and_left C φ₁ φ₂) (hilbertL_or_left C θ₁ θ₂))
        (hilbertL_imp_trans hih
          (HilbertL.aff (hilbertL_and_right C φ₁ φ₂) (hilbertL_or_right C θ₁ θ₂)))
  obtain ⟨φ, hφA, θ, hθB, hred⟩ := himpRed β l₂ h₂
  exact hbad φ hφA θ hθB (hΓ.imp_closed (hΓ.imp_closed (hΓ.conjList1_mem h₁) hprov) hred)

private lemma canonicalR_of_disjoint_impBadSet {C : Set Condition}
    {x t u : CanonicalLState Pr C}
    (h : Disjoint (impBadSet t.carrier u.carrier) x.carrier) : canonicalR x t u := by
  rw [canonicalR_iff]; intro φ θ himp hφ; by_contra hθ
  exact Set.disjoint_left.mp h ⟨φ, hφ, θ, hθ, rfl⟩ himp

private def boxPreimage {C : Set Condition} (s : CanonicalLState Pr C) : Set (Formula Pr) :=
  { φ | .box φ ∈ s.carrier }

private lemma isTheoryL_boxPreimage {C : Set Condition} (s : CanonicalLState Pr C) :
    IsTheoryL C (boxPreimage s) :=
  (isTheoryL_iff C _).mpr
    ⟨fun ha hb => s.isTheoryL.imp_closed (s.isTheoryL.and_mem ha hb) (hilbertL_box_and_imp C _ _),
      fun ha himp => s.isTheoryL.imp_closed ha (HilbertL.boxMon himp)⟩

private lemma canonicalQ_of_boxPreimage_subset {C : Set Condition}
    {s x : CanonicalLState Pr C} (h : boxPreimage s ⊆ x.carrier) : canonicalQ s x :=
  (canonicalQ_iff s x).mpr fun _ hbox => h hbox

private lemma canonicity_condDN {C : Set Condition} (hDN : .condDN ∈ C)
    (s : CanonicalLState Pr C) : canonicalStar (canonicalStar s) = s := by
  ext φ; rw [mem_canonicalStar_iff, mem_canonicalStar_iff, not_not]
  exact ⟨fun h => s.isTheoryL.imp_closed h (hilbertL_dne hDN φ),
    fun h => s.isTheoryL.imp_closed h (hilbertL_dni hDN φ)⟩

private lemma canonicity_condCp {C : Set Condition} (hCp : .condCp ∈ C)
    {s t u : CanonicalLState Pr C} (hr : canonicalR s t u) :
    canonicalR s (canonicalStar u) (canonicalStar t) := by
  rw [canonicalR_iff] at hr ⊢
  intro φ ψ himp hφu
  rw [mem_canonicalStar_iff] at hφu ⊢
  intro hnψt
  have hax : HilbertL C (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) := by
    simpa using hilbertL_cond_subst3 hCp condAxiom_condCp φ ψ ψ
  exact hφu (hr (s.isTheoryL.imp_closed himp hax) hnψt)

private lemma canonicity_condWB {C : Set Condition} (hWB : .condWB ∈ C)
    {s t u : CanonicalLState Pr C} (hr : canonicalR s t u) :
    ∃ x : CanonicalLState Pr C, canonicalR s x u ∧ canonicalR s t x := by
  have hind : IndependentL C (stepSet s t) (coStepSet s u) := by
    refine independentL_of_isTheoryL_orClosed (isTheoryL_stepSet s t)
      (fun ha hb => or_mem_coStepSet s u ha hb) fun δ ⟨φ, hφt, hφδ⟩ ⟨ψ, hψu, hδψ⟩ => ?_
    have hax : HilbertL C (.imp (.and (.imp φ δ) (.imp δ ψ)) (.imp φ ψ)) := by
      simpa using hilbertL_cond_subst3 hWB condAxiom_condWB φ δ ψ
    have hφψ : .imp φ ψ ∈ s.carrier :=
      s.isTheoryL.imp_closed (s.isTheoryL.and_mem hφδ hδψ) hax
    exact hψu ((canonicalR_iff s t u).mp hr hφψ hφt)
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨⟨Θ, hprime⟩, canonicalR_of_disjoint_coStepSet hdisj,
    canonicalR_of_stepSet_subset hsub⟩

private lemma canonicity_condX {C : Set Condition} (hX : .condX ∈ C)
    {s : CanonicalLState Pr C} (hsL : s ∈ (canonicalLFrame C).L) :
    canonicalStar s ≤ s := by
  rw [mem_canonicalLFrame_L_iff] at hsL
  rw [CanonicalLState.le_iff_subset]
  intro φ hφ
  rw [mem_canonicalStar_iff] at hφ
  have hex : HilbertL C (.or φ (.neg φ)) := by
    simpa using hilbertL_cond_subst3 hX condAxiom_condX φ φ φ
  exact (s.isPrime.or_mem (hsL ((mem_theoremsL_iff C _).mpr hex))).resolve_right hφ

private lemma canonicity_condB {C : Set Condition} (hB : .condB ∈ C)
    {s t u v x : CanonicalLState Pr C} (hr1 : canonicalR s t x) (hr2 : canonicalR x u v) :
    ∃ y : CanonicalLState Pr C, canonicalR s y v ∧ canonicalR t u y := by
  have hind : IndependentL C (stepSet t u) (coStepSet s v) := by
    refine independentL_of_isTheoryL_orClosed (isTheoryL_stepSet t u)
      (fun ha hb => or_mem_coStepSet s v ha hb) fun δ ⟨ψ, hψu, hψδ⟩ ⟨θ, hθv, hδθ⟩ => ?_
    have hax : HilbertL C (.imp (.imp δ θ) (.imp (.imp ψ δ) (.imp ψ θ))) := by
      simpa using hilbertL_cond_subst3 hB condAxiom_condB δ θ ψ
    have hstep1 : .imp (.imp ψ δ) (.imp ψ θ) ∈ s.carrier :=
      s.isTheoryL.imp_closed hδθ hax
    have hψθ : .imp ψ θ ∈ x.carrier := (canonicalR_iff s t x).mp hr1 hstep1 hψδ
    exact hθv ((canonicalR_iff x u v).mp hr2 hψθ hψu)
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨⟨Θ, hprime⟩, canonicalR_of_disjoint_coStepSet hdisj,
    canonicalR_of_stepSet_subset hsub⟩

private lemma canonicity_condCB {C : Set Condition} (hCB : .condCB ∈ C)
    {s t u v x : CanonicalLState Pr C} (hr1 : canonicalR s t x) (hr2 : canonicalR x u v) :
    ∃ y : CanonicalLState Pr C, canonicalR t y v ∧ canonicalR s u y := by
  have hind : IndependentL C (stepSet s u) (coStepSet t v) := by
    refine independentL_of_isTheoryL_orClosed (isTheoryL_stepSet s u)
      (fun ha hb => or_mem_coStepSet t v ha hb) fun δ ⟨ψ, hψu, hψδ⟩ ⟨θ, hθv, hδθ⟩ => ?_
    have hax : HilbertL C (.imp (.imp ψ δ) (.imp (.imp δ θ) (.imp ψ θ))) := by
      simpa using hilbertL_cond_subst3 hCB condAxiom_condCB ψ δ θ
    have hstep1 : .imp (.imp δ θ) (.imp ψ θ) ∈ s.carrier :=
      s.isTheoryL.imp_closed hψδ hax
    have hψθ : .imp ψ θ ∈ x.carrier := (canonicalR_iff s t x).mp hr1 hstep1 hδθ
    exact hθv ((canonicalR_iff x u v).mp hr2 hψθ hψu)
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨⟨Θ, hprime⟩, canonicalR_of_disjoint_coStepSet hdisj,
    canonicalR_of_stepSet_subset hsub⟩

private lemma canonicity_condW {C : Set Condition} (hW : .condW ∈ C)
    {s t u : CanonicalLState Pr C} (hr : canonicalR s t u) :
    ∃ x : CanonicalLState Pr C, canonicalR s t x ∧ canonicalR x t u := by
  have hind : IndependentL C (stepSet s t) (impBadSet t.carrier u.carrier) := by
    refine independentL_of_isTheoryL_impBadSet (isTheoryL_stepSet s t)
      (fun ha hb => t.isTheoryL.and_mem ha hb) (fun hor => u.isPrime.or_mem hor)
      fun φ₂ hφ₂t θ hθu ⟨φ₁, hφ₁t, hstep⟩ => ?_
    let φ : Formula Pr := .and φ₁ φ₂
    have hnest : HilbertL C (.imp (.imp φ₁ (.imp φ₂ θ)) (.imp φ (.imp φ θ))) :=
      HilbertL.aff (hilbertL_and_left C φ₁ φ₂)
        (HilbertL.aff (hilbertL_and_right C φ₁ φ₂) (hilbertL_imp_refl C θ))
    have hax : HilbertL C (.imp (.imp φ (.imp φ θ)) (.imp φ θ)) := by
      simpa using hilbertL_cond_subst3 hW condAxiom_condW φ θ θ
    have hφθ : .imp φ θ ∈ s.carrier :=
      s.isTheoryL.imp_closed hstep (hilbertL_imp_trans hnest hax)
    exact hθu ((canonicalR_iff s t u).mp hr hφθ (t.isTheoryL.and_mem hφ₁t hφ₂t))
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨⟨Θ, hprime⟩, canonicalR_of_stepSet_subset hsub,
    canonicalR_of_disjoint_impBadSet hdisj⟩

private lemma canonicity_condC {C : Set Condition} (hC : .condC ∈ C)
    {s t u v x : CanonicalLState Pr C} (hr1 : canonicalR s t x) (hr2 : canonicalR x u v) :
    ∃ y : CanonicalLState Pr C, canonicalR s u y ∧ canonicalR y t v := by
  have hind : IndependentL C (stepSet s u) (impBadSet t.carrier v.carrier) := by
    refine independentL_of_isTheoryL_impBadSet (isTheoryL_stepSet s u)
      (fun ha hb => t.isTheoryL.and_mem ha hb) (fun hor => v.isPrime.or_mem hor)
      fun φ hφt θ hθv ⟨ψ, hψu, hstep⟩ => ?_
    have hax : HilbertL C (.imp (.imp ψ (.imp φ θ)) (.imp φ (.imp ψ θ))) := by
      simpa using hilbertL_cond_subst3 hC condAxiom_condC ψ φ θ
    have hswap : .imp φ (.imp ψ θ) ∈ s.carrier := s.isTheoryL.imp_closed hstep hax
    have hψθ : .imp ψ θ ∈ x.carrier := (canonicalR_iff s t x).mp hr1 hswap hφt
    exact hθv ((canonicalR_iff x u v).mp hr2 hψθ hψu)
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨⟨Θ, hprime⟩, canonicalR_of_stepSet_subset hsub,
    canonicalR_of_disjoint_impBadSet hdisj⟩

private lemma canonicity_condM {C : Set Condition} (hM : .condM ∈ C)
    {s t u : CanonicalLState Pr C} (hr : canonicalR s t u) : s ≤ u ∨ t ≤ u := by
  by_contra hnot
  push Not at hnot
  rw [CanonicalLState.le_iff_subset, CanonicalLState.le_iff_subset,
    Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨α, hαs, hαu⟩, ⟨β, hβt, hβu⟩⟩ := hnot
  let γ : Formula Pr := .or α β
  have hγs : γ ∈ s.carrier := s.isTheoryL.imp_closed hαs (hilbertL_or_left C α β)
  have hγt : γ ∈ t.carrier := t.isTheoryL.imp_closed hβt (hilbertL_or_right C α β)
  have hax : HilbertL C (.imp γ (.imp γ γ)) := by
    simpa using hilbertL_cond_subst3 hM condAxiom_condM γ γ γ
  have hγu : γ ∈ u.carrier :=
    (canonicalR_iff s t u).mp hr (s.isTheoryL.imp_closed hγs hax) hγt
  exact (u.isPrime.or_mem hγu).elim hαu hβu

private lemma canonicity_condER {C : Set Condition} (hER : .condER ∈ C)
    (s : CanonicalLState Pr C) :
    ∃ x ∈ (canonicalLFrame C).L, canonicalR s x s := by
  have hind : IndependentL C (theoremsL C) (coStepSet s s) := by
    refine independentL_of_isTheoryL_orClosed (isTheoryL_theoremsL C)
      (fun ha hb => or_mem_coStepSet s s ha hb) fun δ hδ ⟨ψ, hψs, hδψ⟩ => ?_
    have her : HilbertL C (.imp (.imp δ ψ) ψ) :=
      HilbertL.er hER ((mem_theoremsL_iff C δ).mp hδ)
    exact hψs (s.isTheoryL.imp_closed hδψ her)
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨⟨Θ, hprime⟩, (mem_canonicalLFrame_L_iff C ⟨Θ, hprime⟩).mpr hsub,
    canonicalR_of_disjoint_coStepSet hdisj⟩

private lemma canonicity_condNec {C : Set Condition} (hNec : .condNec ∈ C)
    {x s : CanonicalLState Pr C} (hxL : x ∈ (canonicalLFrame C).L) (hq : canonicalQ x s) :
    s ∈ (canonicalLFrame C).L := by
  rw [mem_canonicalLFrame_L_iff] at hxL ⊢
  intro φ hφ
  exact (canonicalQ_iff x s).mp hq
    (hxL ((mem_theoremsL_iff C (.box φ)).mpr
      (HilbertL.nec hNec ((mem_theoremsL_iff C φ).mp hφ))))

private lemma canonicity_condBoxK {C : Set Condition} (hK : .condBoxK ∈ C)
    {s t u x : CanonicalLState Pr C} (hr : canonicalR s t x) (hq : canonicalQ x u) :
    ∃ y z : CanonicalLState Pr C, canonicalQ t y ∧ canonicalQ s z ∧ canonicalR z y u := by
  have hindZ : IndependentL C (boxPreimage s) (impBadSet (boxPreimage t) u.carrier) := by
    refine independentL_of_isTheoryL_impBadSet (isTheoryL_boxPreimage s)
      (fun ha hb => (isTheoryL_boxPreimage t).and_mem ha hb) (fun hor => u.isPrime.or_mem hor)
      fun φ hφt ψ hψu hboxImp => ?_
    have hax : HilbertL C (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) := by
      simpa using hilbertL_cond_subst3 hK condAxiom_condBoxK φ ψ ψ
    have hstep : .imp (.box φ) (.box ψ) ∈ s.carrier := s.isTheoryL.imp_closed hboxImp hax
    have hboxψ : .box ψ ∈ x.carrier := (canonicalR_iff s t x).mp hr hstep hφt
    exact hψu ((canonicalQ_iff x u).mp hq hboxψ)
  obtain ⟨Θz, hz_prime, hz_sub, hz_disj⟩ := extension_L hindZ
  let z : CanonicalLState Pr C := ⟨Θz, hz_prime⟩
  have hindY : IndependentL C (boxPreimage t) (coStepSet z u) := by
    refine independentL_of_isTheoryL_orClosed (isTheoryL_boxPreimage t)
      (fun ha hb => or_mem_coStepSet z u ha hb) fun φ hφt ⟨ψ, hψu, hφψ⟩ => ?_
    exact Set.disjoint_left.mp hz_disj ⟨φ, hφt, ψ, hψu, rfl⟩ hφψ
  obtain ⟨Θy, hy_prime, hy_sub, hy_disj⟩ := extension_L hindY
  exact ⟨⟨Θy, hy_prime⟩, z, canonicalQ_of_boxPreimage_subset hy_sub,
    canonicalQ_of_boxPreimage_subset hz_sub, canonicalR_of_disjoint_coStepSet hy_disj⟩

private lemma canonicity_condBoxT {C : Set Condition} (hT : .condBoxT ∈ C)
    (s : CanonicalLState Pr C) : canonicalQ s s := by
  rw [canonicalQ_iff]
  intro φ hbox
  have hax : HilbertL C (.imp (.box φ) φ) := by
    simpa using hilbertL_cond_subst3 hT condAxiom_condBoxT φ φ φ
  exact s.isTheoryL.imp_closed hbox hax

private lemma canonicity_condBoxD {C : Set Condition} (hD : .condBoxD ∈ C)
    (s : CanonicalLState Pr C) :
    ∃ x : CanonicalLState Pr C,
      canonicalQ s (canonicalStar x) ∧ canonicalQ (canonicalStar s) x := by
  let Δ : Set (Formula Pr) := { δ | ∃ φ, .box φ ∈ s.carrier ∧ δ = .neg φ }
  have hind : IndependentL C (boxPreimage (canonicalStar s)) Δ := by
    rw [independentL_iff]
    rintro ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩
    have hnegRed : ∀ (ψ : Formula Pr) (l : List (Formula Pr)),
        (∀ z ∈ ψ :: l, z ∈ Δ) →
        ∃ φ, .box φ ∈ s.carrier ∧ HilbertL C (.imp (Formula.disjList1 ψ l) (.neg φ)) := by
      intro ψ l
      induction l generalizing ψ with
      | nil =>
        intro h
        obtain ⟨φ, hbox, rfl⟩ := h ψ List.mem_cons_self
        exact ⟨φ, hbox, hilbertL_imp_refl C (.neg φ)⟩
      | cons γ t ih =>
        intro h
        obtain ⟨φ₁, hbox₁, rfl⟩ := h ψ List.mem_cons_self
        obtain ⟨φ₂, hbox₂, hih⟩ := ih γ fun z hz => h z (List.mem_cons_of_mem _ hz)
        refine ⟨.and φ₁ φ₂, s.isTheoryL.imp_closed (s.isTheoryL.and_mem hbox₁ hbox₂)
          (hilbertL_box_and_imp C φ₁ φ₂), ?_⟩
        rw [Formula.disjList1_cons]
        exact hilbertL_or_imp (HilbertL.con (hilbertL_and_left C φ₁ φ₂))
          (hilbertL_imp_trans hih (HilbertL.con (hilbertL_and_right C φ₁ φ₂)))
    obtain ⟨φ, hboxφ, hred⟩ := hnegRed β l₂ h₂
    have hth := isTheoryL_boxPreimage (canonicalStar s)
    have hnφ_mem : .neg φ ∈ boxPreimage (canonicalStar s) :=
      hth.imp_closed (hth.imp_closed (hth.conjList1_mem h₁) hprov) hred
    have hnboxnφ_not : .neg (.box (.neg φ)) ∉ s.carrier :=
      (mem_canonicalStar_iff s (.box (.neg φ))).mp hnφ_mem
    have hax : HilbertL C (.imp (.box φ) (.neg (.box (.neg φ)))) := by
      simpa using hilbertL_cond_subst3 hD condAxiom_condBoxD φ φ φ
    exact hnboxnφ_not (s.isTheoryL.imp_closed hboxφ hax)
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  refine ⟨⟨Θ, hprime⟩, ?_, canonicalQ_of_boxPreimage_subset hsub⟩
  rw [canonicalQ_iff]
  intro φ hbox
  rw [mem_canonicalStar_iff]
  exact fun hnφ => Set.disjoint_left.mp hdisj ⟨φ, hbox, rfl⟩ hnφ

private lemma canonicity_condBox4 {C : Set Condition} (h4 : .condBox4 ∈ C)
    {s t u : CanonicalLState Pr C} (hq1 : canonicalQ s t) (hq2 : canonicalQ t u) :
    canonicalQ s u := by
  rw [canonicalQ_iff] at hq1 hq2 ⊢
  intro φ hbox
  have hax : HilbertL C (.imp (.box φ) (.box (.box φ))) := by
    simpa using hilbertL_cond_subst3 h4 condAxiom_condBox4 φ φ φ
  exact hq2 (hq1 (s.isTheoryL.imp_closed hbox hax))

private lemma canonicity_condBox5 {C : Set Condition} (h5 : .condBox5 ∈ C)
    {s t u : CanonicalLState Pr C}
    (hqsu : canonicalQ (canonicalStar s) u) (hqst : canonicalQ s t) :
    canonicalQ (canonicalStar t) u := by
  rw [canonicalQ_iff] at hqsu hqst ⊢
  intro φ hboxt
  rw [mem_canonicalStar_iff] at hboxt
  have hboxs : .box φ ∈ (canonicalStar s).carrier := by
    rw [mem_canonicalStar_iff]
    intro hnboxs
    have hax : HilbertL C (.imp (.neg (.box φ)) (.box (.neg (.box φ)))) := by
      simpa using hilbertL_cond_subst3 h5 condAxiom_condBox5 φ φ φ
    exact hboxt (hqst (s.isTheoryL.imp_closed hnboxs hax))
  exact hqsu hboxs

/-- Every modular frame condition `c ∈ C` with `c ≠ Condition.condRd` holds unconditionally on
`canonicalLFrame C`. -/
theorem canonicalLFrame_satisfiesCond_of_ne_condRd {C : Set Condition} {c : Condition}
    (hc : c ∈ C) (hne : c ≠ .condRd) :
    (canonicalLFrame (Pr := Pr) C).SatisfiesCond c := by
  rw [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
  simp only [canonicalLFrame_toFrame, canonicalFrame_R, canonicalFrame_star, canonicalFrame_Q]
  cases c with
  | condDN => exact canonicity_condDN hc
  | condCp => exact fun hr => canonicity_condCp hc hr
  | condWB => exact fun hr => canonicity_condWB hc hr
  | condX => exact fun hsL => canonicity_condX hc hsL
  | condRd => exact (hne rfl).elim
  | condB => exact fun hr1 hr2 => canonicity_condB hc hr1 hr2
  | condCB => exact fun hr1 hr2 => canonicity_condCB hc hr1 hr2
  | condW => exact fun hr => canonicity_condW hc hr
  | condC => exact fun hr1 hr2 => canonicity_condC hc hr1 hr2
  | condM => exact fun hr => canonicity_condM hc hr
  | condER => exact canonicity_condER hc
  | condNec => exact fun hxL hq => canonicity_condNec hc hxL hq
  | condBoxK => exact fun hr hq => canonicity_condBoxK hc hr hq
  | condBoxT => exact canonicity_condBoxT hc
  | condBoxD => exact canonicity_condBoxD hc
  | condBox4 => exact fun hq1 hq2 => canonicity_condBox4 hc hq1 hq2
  | condBox5 => exact fun hqsu hqst => canonicity_condBox5 hc hqsu hqst

/-- When both `Condition.condRd ∈ C` and `Condition.condDN ∈ C`, the canonical `L`-frame
`canonicalLFrame C` satisfies `Condition.condRd` (`∀ s, canonicalR s (canonicalStar s) s`). -/
theorem canonicalLFrame_satisfiesCond_condRd {C : Set Condition}
    (hRd : .condRd ∈ C) (hDN : .condDN ∈ C) :
    (canonicalLFrame (Pr := Pr) C).SatisfiesCond .condRd := by
  rw [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
  simp only [canonicalLFrame_toFrame, canonicalFrame_R, canonicalFrame_star]
  intro s
  rw [canonicalR_iff]
  intro φ ψ himp hφstar
  rw [mem_canonicalStar_iff] at hφstar
  let χ : Formula Pr := .and φ (.neg ψ)
  have h1 : HilbertL C (.imp χ φ) := hilbertL_and_left C φ (.neg ψ)
  have h2 : HilbertL C (.imp ψ (.neg χ)) :=
    hilbertL_imp_trans (hilbertL_dni hDN ψ)
      (HilbertL.con (hilbertL_and_right C φ (.neg ψ)))
  have h3 : HilbertL C (.imp (.imp φ ψ) (.imp χ (.neg χ))) := HilbertL.aff h1 h2
  have h4 : HilbertL C (.imp (.imp χ (.neg χ)) (.neg χ)) := by
    simpa using hilbertL_cond_subst3 hRd condAxiom_condRd χ χ χ
  have h5 : HilbertL C (.imp (.neg χ) (.or (.neg φ) (.neg (.neg ψ)))) :=
    hilbertL_neg_and_imp C φ (.neg ψ)
  have h6 : HilbertL C (.imp (.or (.neg φ) (.neg (.neg ψ))) (.or (.neg φ) ψ)) :=
    hilbertL_or_imp (hilbertL_or_left C (.neg φ) ψ)
      (hilbertL_imp_trans (hilbertL_dne hDN ψ) (hilbertL_or_right C (.neg φ) ψ))
  have himp_or : HilbertL C (.imp (.imp φ ψ) (.or (.neg φ) ψ)) :=
    hilbertL_imp_trans h3 (hilbertL_imp_trans h4 (hilbertL_imp_trans h5 h6))
  exact (s.isPrime.or_mem (s.isTheoryL.imp_closed himp himp_or)).resolve_left hφstar

/-- Whenever `.condRd ∈ C → .condDN ∈ C`, `canonicalLFrame C` satisfies every condition in `C`. -/
theorem canonicalLFrame_satisfiesConds {C : Set Condition}
    (hRd : .condRd ∈ C → .condDN ∈ C) :
    (canonicalLFrame (Pr := Pr) C).SatisfiesConds C := by
  rw [LFrame.satisfiesConds_def]
  intro c hc
  by_cases heq : c = .condRd
  · subst heq
    exact canonicalLFrame_satisfiesCond_condRd hc (hRd hc)
  · exact canonicalLFrame_satisfiesCond_of_ne_condRd hc heq

end Canonicity

/-! ### Completeness of `HilbertL` over `L`-Models and Named Relevant Modal Logics -/

section ModalExtensions

/-- Preservation of `.condRd ∈ C → .condDN ∈ C` under `Condition.extR`. -/
lemma condRd_imp_condDN_extR {C : Set Condition} (h : .condRd ∈ C → .condDN ∈ C) :
    .condRd ∈ Condition.extR C → .condDN ∈ Condition.extR C :=
  fun hm => hm.elim (fun h1 => by cases h1) (fun h2 => Or.inr (h h2))

/-- Preservation of `.condRd ∈ C → .condDN ∈ C` under `Condition.extK`. -/
lemma condRd_imp_condDN_extK {C : Set Condition} (h : .condRd ∈ C → .condDN ∈ C) :
    .condRd ∈ Condition.extK C → .condDN ∈ Condition.extK C :=
  fun hm => hm.elim (fun h1 => by cases h1) (fun h2 => Or.inr (condRd_imp_condDN_extR h h2))

/-- Preservation of `.condRd ∈ C → .condDN ∈ C` under `Condition.extT`. -/
lemma condRd_imp_condDN_extT {C : Set Condition} (h : .condRd ∈ C → .condDN ∈ C) :
    .condRd ∈ Condition.extT C → .condDN ∈ Condition.extT C :=
  fun hm => hm.elim (fun h1 => by cases h1) (fun h2 => Or.inr (h h2))

/-- Preservation of `.condRd ∈ C → .condDN ∈ C` under `Condition.extD`. -/
lemma condRd_imp_condDN_extD {C : Set Condition} (h : .condRd ∈ C → .condDN ∈ C) :
    .condRd ∈ Condition.extD C → .condDN ∈ Condition.extD C :=
  fun hm => hm.elim (fun h1 => by cases h1) (fun h2 => Or.inr (h h2))

/-- Preservation of `.condRd ∈ C → .condDN ∈ C` under `Condition.ext4`. -/
lemma condRd_imp_condDN_ext4 {C : Set Condition} (h : .condRd ∈ C → .condDN ∈ C) :
    .condRd ∈ Condition.ext4 C → .condDN ∈ Condition.ext4 C :=
  fun hm => hm.elim (fun h1 => by cases h1) (fun h2 => Or.inr (h h2))

/-- Preservation of `.condRd ∈ C → .condDN ∈ C` under `Condition.ext5`. -/
lemma condRd_imp_condDN_ext5 {C : Set Condition} (h : .condRd ∈ C → .condDN ∈ C) :
    .condRd ∈ Condition.ext5 C → .condDN ∈ Condition.ext5 C :=
  fun hm => hm.elim (fun h1 => by cases h1) (fun h2 => Or.inr (h h2))

end ModalExtensions

section Completeness

variable {Pr : Type u} [Infinite Pr]

/-- Completeness of `HilbertL C` over `L`-models: whenever `.condRd ∈ C → .condDN ∈ C`, every
formula valid in all `L`-models for `C` (`ValidL C φ`) is derivable in `HilbertL C`. -/
theorem hilbertL_of_validL {C : Set Condition} (hRd : .condRd ∈ C → .condDN ∈ C)
    {φ : Formula Pr} (hval : ValidL C φ) : HilbertL C φ := by
  rw [hilbertL_iff_canonicalLModel_valid]
  exact (validL_iff C φ).mp hval (canonicalLFrame C)
    (canonicalLFrame_satisfiesConds hRd) (canonicalLModel C) (canonicalLModel_frame C)

/-- Soundness and completeness of `HilbertL C` over `L`-models (`Th(L) = L`) whenever
`.condRd ∈ C → .condDN ∈ C`. -/
theorem hilbertL_iff_validL {C : Set Condition} (hRd : .condRd ∈ C → .condDN ∈ C)
    (φ : Formula Pr) : HilbertL C φ ↔ ValidL C φ :=
  ⟨validL_of_hilbertL, hilbertL_of_validL hRd⟩

/-- Unconditional soundness and completeness of `BM.C` (`C = ∅`). -/
theorem hilbertL_iff_validL_bmC (φ : Formula Pr) : HilbertL ∅ φ ↔ ValidL ∅ φ :=
  hilbertL_iff_validL (fun h => False.elim h) φ

/-- Unconditional soundness and completeness of `DW.C` (`Condition.dwC`). -/
theorem hilbertL_iff_validL_dwC (φ : Formula Pr) :
    HilbertL Condition.dwC φ ↔ ValidL Condition.dwC φ :=
  hilbertL_iff_validL (fun h => by cases h) φ

/-- Unconditional soundness and completeness of `TW.C` (`Condition.twC`). -/
theorem hilbertL_iff_validL_twC (φ : Formula Pr) :
    HilbertL Condition.twC φ ↔ ValidL Condition.twC φ :=
  hilbertL_iff_validL (by rintro (h | h | h) <;> cases h) φ

/-- Unconditional soundness and completeness of `T.C` formulated with double negation
(`Condition.tCDN`). -/
theorem hilbertL_iff_validL_tCDN (φ : Formula Pr) :
    HilbertL Condition.tCDN φ ↔ ValidL Condition.tCDN φ :=
  hilbertL_iff_validL (fun _ => Set.mem_insert _ _) φ

/-- Unconditional soundness and completeness of `E.C` (`Condition.eC`). -/
theorem hilbertL_iff_validL_eC (φ : Formula Pr) :
    HilbertL Condition.eC φ ↔ ValidL Condition.eC φ :=
  hilbertL_iff_validL (fun _ => Set.mem_insert _ _) φ

/-- Unconditional soundness and completeness of `R.C` (`Condition.rC`). -/
theorem hilbertL_iff_validL_rC (φ : Formula Pr) :
    HilbertL Condition.rC φ ↔ ValidL Condition.rC φ :=
  hilbertL_iff_validL (fun _ => Set.mem_insert _ _) φ

/-- Unconditional soundness and completeness of `RM.C` (`Condition.rmC`). -/
theorem hilbertL_iff_validL_rmC (φ : Formula Pr) :
    HilbertL Condition.rmC φ ↔ ValidL Condition.rmC φ :=
  hilbertL_iff_validL (fun _ => Set.mem_insert _ _) φ

/-! ### Sharpness Counterexample for `(Rd)` Without Double Negation `(DN)` -/

/-- Every `L`-frame satisfying `Condition.condRd` (`R s s* s`) satisfies `s* ≤ s` for all
`s ∈ L` by `LFrame.L_order`, so `p₀ ∨ ¬p₀` is valid across all `L`-models for `C`. -/
theorem validL_or_neg_of_condRd {C : Set Condition} (hRd : .condRd ∈ C) :
    ValidL C (.or (.var (pVar0 : Pr)) (.neg (.var pVar0))) := by
  rw [validL_iff]
  intro S _ F hFC M hMF
  rcases M with ⟨F', V, hV⟩
  cases hMF
  have hRdF : ∀ s : S, F'.R s (F'.star s) s := by
    have h := (LFrame.satisfiesConds_def F' C).mp hFC .condRd hRd
    rw [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def] at h
    exact h
  rw [LModel.valid_iff]
  intro s hsL
  rw [Model.satisfies_or, Model.satisfies_neg]
  by_cases hp : ({ frame := F'.toFrame, val := V, val_upper := hV } : Model S Pr).Satisfies
      s (.var pVar0)
  · exact Or.inl hp
  · exact Or.inr fun hstar =>
      hp (Model.satisfies_mono _ (F'.L_order hsL (hRdF s)) hstar)

private def g3Imp (a b : Fin 3) : Fin 3 := if a ≤ b then 2 else b

private def g3Neg (a : Fin 3) : Fin 3 := if a = 0 then 2 else 0

private def g3Eval (v : Pr → Fin 3) : Formula Pr → Fin 3
  | .var p => v p
  | .and φ ψ => min (g3Eval v φ) (g3Eval v ψ)
  | .or φ ψ => max (g3Eval v φ) (g3Eval v ψ)
  | .imp φ ψ => g3Imp (g3Eval v φ) (g3Eval v ψ)
  | .neg φ => g3Neg (g3Eval v φ)
  | .box φ => g3Eval v φ
  | .boxL φ => g3Eval v φ

omit [Infinite Pr] in
private lemma g3Eval_subst (v : Pr → Fin 3) (σ : Pr → Formula Pr) (φ : Formula Pr) :
    g3Eval v (φ.subst σ) = g3Eval (fun p => g3Eval v (σ p)) φ := by
  induction φ <;> simp [g3Eval, *]

private lemma g3Imp_eq_two_iff : ∀ a b : Fin 3, g3Imp a b = 2 ↔ a ≤ b := by decide

private lemma g3Imp_aff :
    ∀ {a a' b b' : Fin 3}, a' ≤ a → b ≤ b' → g3Imp (g3Imp a b) (g3Imp a' b') = 2 := by decide

private lemma g3Imp_con :
    ∀ {a b : Fin 3}, a ≤ b → g3Imp (g3Neg b) (g3Neg a) = 2 := by decide

private lemma g3Eval_eq_two_of_hilbertL_condRd {φ : Formula Pr}
    (h : HilbertL {.condRd} φ) : ∀ v : Pr → Fin 3, g3Eval v φ = 2 := by
  induction h with
  | base hax =>
    intro v
    rw [isBaseAxiomL_iff] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [g3Eval] <;>
      generalize v pVar0 = a, v pVar1 = b, v pVar2 = c <;>
      revert a b c <;> decide
  | cond hc hax =>
    intro v
    obtain rfl : _ = Condition.condRd := hc
    rw [condAxiom_condRd, Option.some.injEq] at hax
    subst hax
    exact (by decide : ∀ a : Fin 3, g3Imp (g3Imp a (g3Neg a)) (g3Neg a) = 2) (v pVar0)
  | us σ _ ih => intro v; rw [g3Eval_subst]; exact ih (fun p => g3Eval v (σ p))
  | mp _ _ ih1 ih2 =>
    intro v
    have hle : g3Eval v _ ≤ g3Eval v _ := (g3Imp_eq_two_iff _ _).mp (ih1 v)
    rw [ih2 v] at hle
    exact (by decide : ∀ {x : Fin 3}, 2 ≤ x → x = 2) hle
  | adj _ _ ih1 ih2 => intro v; simp only [g3Eval, ih1 v, ih2 v]; decide
  | aff _ _ ih1 ih2 =>
    intro v
    exact g3Imp_aff ((g3Imp_eq_two_iff _ _).mp (ih1 v)) ((g3Imp_eq_two_iff _ _).mp (ih2 v))
  | con _ ih => intro v; exact g3Imp_con ((g3Imp_eq_two_iff _ _).mp (ih v))
  | boxLMon _ ih => exact ih
  | boxMon _ ih => exact ih
  | er hc _ _ => cases hc
  | nec hc _ _ => cases hc

/-- The excluded-middle formula `p₀ ∨ ¬p₀` is not derivable in `HilbertL {.condRd}`. -/
theorem not_hilbertL_or_neg_condRd :
    ¬ HilbertL {.condRd} (.or (.var (pVar0 : Pr)) (.neg (.var pVar0))) := by
  intro h
  have heval := g3Eval_eq_two_of_hilbertL_condRd h (fun _ => 1)
  simp only [g3Eval] at heval
  exact (by decide : max (1 : Fin 3) (g3Neg 1) ≠ 2) heval

/-- The canonical `L`-frame `canonicalLFrame {.condRd}` does not satisfy `Condition.condRd`. -/
theorem not_canonicalLFrame_satisfiesCond_condRd :
    ¬ (canonicalLFrame (Pr := Pr) {.condRd}).SatisfiesCond .condRd := by
  intro hRd
  have hconds : (canonicalLFrame (Pr := Pr) {.condRd}).SatisfiesConds {.condRd} := by
    rw [LFrame.satisfiesConds_def]
    rintro c rfl
    exact hRd
  have hval := (validL_iff {.condRd} (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))).mp
    (validL_or_neg_of_condRd (Set.mem_singleton Condition.condRd))
    (canonicalLFrame {.condRd}) hconds (canonicalLModel {.condRd})
    (canonicalLModel_frame {.condRd})
  exact not_hilbertL_or_neg_condRd ((hilbertL_iff_canonicalLModel_valid {.condRd} _).mpr hval)

/-- Counterexample to unrestricted modular completeness for `{Condition.condRd}` without
`Condition.condDN`: `p₀ ∨ ¬p₀` is semantically valid across all `L`-models for `{.condRd}`, yet
not derivable in `HilbertL {.condRd}`. -/
theorem completeness_L_counterexample_condRd_without_condDN :
    ValidL {.condRd} (.or (.var (pVar0 : Pr)) (.neg (.var pVar0))) ∧
      ¬ HilbertL {.condRd} (.or (.var (pVar0 : Pr)) (.neg (.var pVar0))) :=
  ⟨validL_or_neg_of_condRd (Set.mem_singleton Condition.condRd), not_hilbertL_or_neg_condRd⟩

end Completeness

end Papers.arxiv_2206_03109
