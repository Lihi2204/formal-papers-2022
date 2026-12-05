module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, Raheleh Jalali, "Uniform Lyndon Interpolation for Basic Non-normal Modal and
   Conditional Logics", arXiv:2208.05202, https://arxiv.org/abs/2208.05202. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_05202.Completeness

/-!
# Uniform Lyndon Interpolation for Basic Non-normal Modal Logics

Section 4.1, Subsections 4.1.1–4.1.3 (lines 1082–1213), of Akbar
Tabatabai, Iemhoff, and Jalali (arXiv:2208.05202), establishing MULIP for the six `G3W`-based
modal sequent calculi $\mathbf{GM}$, $\mathbf{GMN}$, $\mathbf{GMC}$, $\mathbf{GK}$,
$\mathbf{GE}$, and $\mathbf{GEN}$, and deducing sequent ULIP, logic ULIP, UIP, LIP, and CIP for
the modal logics $\mathsf{E}$, $\mathsf{EN}$, $\mathsf{M}$, $\mathsf{MN}$, $\mathsf{MC}$, and
$\mathsf{K}$ under standard Lean axioms.

## Main declarations

- Modal MULIP: `hasMULIP_GM`, `hasMULIP_GMN`, `hasMULIP_GMC`, `hasMULIP_GK`, `hasMULIP_GE`,
  `hasMULIP_GEN`.
- Sequent ULIP & UIP: `hasSeqULIP_modal`, `hasSeqUIP_modal`.
- Logic ULIP, UIP, LIP, CIP: `hasULIP_modal`, `hasULIP_modal_E`, `hasULIP_modal_EN`,
  `hasULIP_modal_M`, `hasULIP_modal_MN`, `hasULIP_modal_MC`, `hasULIP_modal_K`, `hasUIP_modal`,
  `hasLIP_modal`, `hasCIP_modal`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 4.1.1 (lines 1089–1136): `hasMULIP_GM`, `hasMULIP_GMN`.
- Section 4.1.2 (lines 1137–1156): `hasMULIP_GMC`, `hasMULIP_GK`.
- Section 4.1.3 (lines 1157–1213): `hasMULIP_GE`, `hasMULIP_GEN`.
- Section 4.1 Theorem (lines 1084–1087): `hasSeqULIP_modal`, `hasULIP_modal`, and consequences.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2208_05202

/-! ### Shared Helpers for Modal MULIP -/

section ModalMULIPHelpers

private lemma comp_singleton_left {α : Type u} {k : LogicKind} (S : Sequent α k) (F : Form α k) :
    S.comp ⟨{F}, 0⟩ = ⟨F ::ₘ S.antecedent, S.succedent⟩ :=
  Sequent.ext (by simp only [Sequent.comp_antecedent]; rw [add_comm, Multiset.singleton_add])
    (by simp)

private lemma comp_singleton_right {α : Type u} {k : LogicKind} (T : Sequent α k) (F : Form α k) :
    T.comp ⟨0, {F}⟩ = ⟨T.antecedent, F ::ₘ T.succedent⟩ :=
  Sequent.ext (by simp)
    (by simp only [Sequent.comp_succedent]; rw [add_comm, Multiset.singleton_add])

private lemma add_eq_singleton {β : Type*} {s₁ s₂ : Multiset β} {b : β} (h : s₁ + s₂ = {b}) :
    (s₁ = {b} ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = {b}) := by
  have hcard : s₁.card + s₂.card = 1 := by simpa using congrArg Multiset.card h
  rcases Nat.eq_zero_or_pos s₁.card with h0 | hpos
  · have hs₁ : s₁ = 0 := Multiset.card_eq_zero.mp h0
    subst hs₁; exact Or.inr ⟨rfl, by simpa using h⟩
  · have hs₂ : s₂ = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hs₂; exact Or.inl ⟨by simpa using h, rfl⟩

private lemma isSeqULIPRuleFor_top {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop} {S : Sequent α k} {p : α}
    {pol : Polarity} (hProv : SequentProves G S) :
    IsSeqULIPRuleFor G R S p pol Form.top := by
  rw [isSeqULIPRuleFor_iff]
  refine ⟨Form.polFree_top pol p, fun d a ha ↦ False.elim (by simp at ha),
    SequentProves.weaken hProv ⟨{Form.top}, 0⟩, fun T _ _ ↦ ?_⟩
  rw [comp_singleton_right]
  exact SequentProves.top_right T.antecedent T.succedent

private lemma polFree_neg_box_neg {α : Type u} {A : Form α .modal} {pol : Polarity} {p : α}
    (h : A.PolFree pol p) : A.neg.box.neg.PolFree pol p := by
  simpa [Polarity.dual_dual] using h

private lemma polVars_neg_box_neg {α : Type u} (A : Form α .modal) (d : Polarity) :
    A.neg.box.neg.polVars d = A.polVars d := by
  simp [Polarity.dual_dual]

private lemma polVars_singleton_left_box {α : Type u} (φ : Form α .modal) (d : Polarity) :
    (Sequent.mk {φ} 0).polVars d = (Sequent.mk {φ.box} 0).polVars d := by
  ext a; simp [Sequent.mem_polVars_iff]

private lemma polVars_singleton_right_box {α : Type u} (ψ : Form α .modal) (d : Polarity) :
    (Sequent.mk 0 {ψ}).polVars d = (Sequent.mk 0 {ψ.box}).polVars d := by
  ext a; simp [Sequent.mem_polVars_iff]

private lemma sequent_empty_or_nonempty {α : Type u} {k : LogicKind} (S : Sequent α k) :
    S = ⟨0, 0⟩ ∨ S.antecedent ≠ 0 ∨ S.succedent ≠ 0 := by
  rcases S with ⟨Γ, Δ⟩
  by_cases hΓ : Γ = 0 <;> by_cases hΔ : Δ = 0
  · subst hΓ; subst hΔ; exact Or.inl rfl
  · exact Or.inr (Or.inr hΔ)
  · exact Or.inr (Or.inl hΓ)
  · exact Or.inr (Or.inl hΓ)

private def unbox {α : Type u} : Form α .modal → Form α .modal
  | .box φ => φ
  | φ => φ

private lemma unbox_box {α : Type u} (φ : Form α .modal) : unbox φ.box = φ := rfl

private lemma map_box_map_unbox_eq {α : Type u} {Γ : Multiset (Form α .modal)}
    (h : ∀ χ ∈ Γ, ∃ φ : Form α .modal, χ = φ.box) : (Γ.map unbox).map Form.box = Γ := by
  induction Γ using Multiset.induction with
  | empty => simp
  | cons χ s ih =>
    obtain ⟨φ, rfl⟩ := h χ (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.map_cons, unbox_box,
      ih fun ξ hξ ↦ h ξ (Multiset.mem_cons_of_mem hξ)]

private lemma map_unbox_map_box {α : Type u} (Γ : Multiset (Form α .modal)) :
    (Γ.map Form.box).map unbox = Γ := by
  induction Γ using Multiset.induction with
  | empty => simp
  | cons φ s ih => simp [unbox_box, ih]

private lemma polVars_unbox_left {α : Type u} {Γ : Multiset (Form α .modal)}
    (h : ∀ χ ∈ Γ, ∃ φ : Form α .modal, χ = φ.box) (d : Polarity) :
    (Sequent.mk (Γ.map unbox) 0).polVars d = (Sequent.mk Γ 0).polVars d := by
  ext a
  simp only [Sequent.mem_polVars_iff, Multiset.mem_map, Multiset.notMem_zero, false_and,
    exists_false, or_false]
  constructor
  · rintro ⟨φ, ⟨χ, hχ, rfl⟩, ha⟩
    obtain ⟨ξ, rfl⟩ := h χ hχ
    exact ⟨ξ.box, hχ, by simpa [unbox_box] using ha⟩
  · rintro ⟨χ, hχ, ha⟩
    obtain ⟨ξ, rfl⟩ := h χ hχ
    exact ⟨ξ, ⟨ξ.box, hχ, unbox_box ξ⟩, ha⟩

private lemma polVars_unbox_both {α : Type u} {Γ : Multiset (Form α .modal)}
    (h : ∀ χ ∈ Γ, ∃ φ : Form α .modal, χ = φ.box) (ψ : Form α .modal) (d : Polarity) :
    (Sequent.mk (Γ.map unbox) {ψ}).polVars d = (Sequent.mk Γ {ψ.box}).polVars d := by
  ext a
  simp only [Sequent.mem_polVars_iff, Multiset.mem_map, Multiset.mem_singleton]
  constructor
  · rintro (⟨φ, ⟨χ, hχ, rfl⟩, ha⟩ | ⟨ξ, hξ, ha⟩)
    · obtain ⟨θ, rfl⟩ := h χ hχ
      exact Or.inl ⟨θ.box, hχ, by simpa [unbox_box] using ha⟩
    · exact Or.inr ⟨ψ.box, rfl, by simpa [hξ] using ha⟩
  · rintro (⟨χ, hχ, ha⟩ | ⟨ξ, hξ, ha⟩)
    · obtain ⟨θ, rfl⟩ := h χ hχ
      exact Or.inl ⟨θ, ⟨θ.box, hχ, unbox_box θ⟩, ha⟩
    · exact Or.inr ⟨ψ, rfl, by simpa [hξ] using ha⟩

private lemma polFree_unbox_antecedent {α : Type u} {T : Sequent α .modal} {pol : Polarity}
    {p : α} (hT : T.PolFree pol.dual p)
    (hAnt : ∀ χ ∈ T.antecedent, ∃ φ : Form α .modal, χ = φ.box)
    {Δ' : Multiset (Form α .modal)} (hSuc : ∀ ψ ∈ Δ', ψ.PolFree pol.dual p) :
    (Sequent.mk (T.antecedent.map unbox) Δ').PolFree pol.dual p := by
  rw [Sequent.polFree_iff, Polarity.dual_dual] at hT ⊢
  refine ⟨fun φ hφ ↦ ?_, hSuc⟩
  rw [Multiset.mem_map] at hφ
  obtain ⟨χ, hχ, rfl⟩ := hφ
  obtain ⟨ξ, rfl⟩ := hAnt χ hχ
  simpa [unbox_box] using hT.1 ξ.box hχ

private lemma split_box_pair {α : Type u} {S T : Sequent α .modal} {φ₀ ψ₀ : Form α .modal}
    (hS_ne : S.antecedent ≠ 0 ∨ S.succedent ≠ 0)
    (hT_ne : T.antecedent ≠ 0 ∨ T.succedent ≠ 0)
    (hAnt : S.antecedent + T.antecedent = {φ₀.box})
    (hSuc : S.succedent + T.succedent = {ψ₀.box}) :
    (S = ⟨{φ₀.box}, 0⟩ ∧ T = ⟨0, {ψ₀.box}⟩) ∨
      (S = ⟨0, {ψ₀.box}⟩ ∧ T = ⟨{φ₀.box}, 0⟩) := by
  rcases add_eq_singleton hAnt with ⟨hSa, hTa⟩ | ⟨hSa, hTa⟩ <;>
    rcases add_eq_singleton hSuc with ⟨hSs, hTs⟩ | ⟨hSs, hTs⟩
  · exfalso; rcases hT_ne with h | h <;> exact h (by assumption)
  · exact Or.inl ⟨Sequent.ext hSa hSs, Sequent.ext hTa hTs⟩
  · exact Or.inr ⟨Sequent.ext hSa hSs, Sequent.ext hTa hTs⟩
  · exfalso; rcases hS_ne with h | h <;> exact h (by assumption)

private lemma modal_deriv_nonempty_last {α : Type u} {G : SequentSystem .modal}
    {S T : Sequent α .modal} (hNotProv : ¬ SequentProves G S)
    (hd : ∃ d : SequentDeriv G (S.comp T), d.isModalOrCondLast = true)
    (hEC : G.hasRuleEC = false) (hNW : G.hasRuleNW = false) :
    SequentProves G T ∨
      (S.antecedent ≠ 0 ∨ S.succedent ≠ 0) ∧ (T.antecedent ≠ 0 ∨ T.succedent ≠ 0) ∧
      ((∃ φ₀ ψ₀ : Form α .modal, G.hasRuleE = true ∧
          SequentProves G ⟨{φ₀}, {ψ₀}⟩ ∧ SequentProves G ⟨{ψ₀}, {φ₀}⟩ ∧
          S.antecedent + T.antecedent = {φ₀.box} ∧ S.succedent + T.succedent = {ψ₀.box}) ∨
       (∃ φ₀ ψ₀ : Form α .modal, G.hasRuleM = true ∧
          SequentProves G ⟨{φ₀}, {ψ₀}⟩ ∧
          S.antecedent + T.antecedent = {φ₀.box} ∧ S.succedent + T.succedent = {ψ₀.box}) ∨
       (∃ (l : List (Form α .modal)) (ψ₀ : Form α .modal), G.hasRuleMC = true ∧ l ≠ [] ∧
          SequentProves G ⟨Multiset.ofList l, {ψ₀}⟩ ∧
          S.antecedent + T.antecedent = Multiset.ofList (l.map Form.box) ∧
          S.succedent + T.succedent = {ψ₀.box})) := by
  obtain ⟨d, hdMod⟩ := hd
  have hComp : SequentProves G (S.comp T) := ⟨d⟩
  rcases sequent_empty_or_nonempty S with hS_emp | hS_ne
  · left
    rwa [hS_emp, ← Sequent.empty_def, Sequent.comp_empty_left] at hComp
  rcases sequent_empty_or_nonempty T with hT_emp | hT_ne
  · exfalso
    rw [hT_emp, ← Sequent.empty_def, Sequent.comp_empty_right] at hComp
    exact hNotProv hComp
  generalize hSq : S.comp T = Sq at d
  have hAnt : Sq.antecedent = S.antecedent + T.antecedent := by
    rw [← hSq, Sequent.comp_antecedent]
  have hSuc : Sq.succedent = S.succedent + T.succedent := by
    rw [← hSq, Sequent.comp_succedent]
  cases d with
  | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR =>
    exfalso
    rw [SequentDeriv.isModalOrCondLast_def, SequentDeriv.isAxiomLast_def,
      SequentDeriv.isG3WRuleLast_def] at hdMod
    exact Bool.false_ne_true hdMod
  | ruleEC h _ _ _ _ _ _ _ =>
    exfalso; rw [hEC] at h; exact Bool.false_ne_true h
  | ruleNW h _ _ _ _ =>
    exfalso; rw [hNW] at h; exact Bool.false_ne_true h
  | ruleN _ ψ₀ _ =>
    exfalso
    have hA0 : S.antecedent = 0 ∧ T.antecedent = 0 := by
      have hc : S.antecedent.card + T.antecedent.card = 0 := by
        simpa using congrArg Multiset.card hAnt.symm
      exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩
    rcases add_eq_singleton hSuc.symm with ⟨_, hT_suc⟩ | ⟨hS_suc, _⟩
    · rcases hT_ne with h | h
      · exact h hA0.2
      · exact h hT_suc
    · rcases hS_ne with h | h
      · exact h hA0.1
      · exact h hS_suc
  | ruleE h φ₀ ψ₀ d₁ d₂ =>
    exact Or.inr ⟨hS_ne, hT_ne, Or.inl ⟨φ₀, ψ₀, h, ⟨d₁⟩, ⟨d₂⟩, hAnt.symm, hSuc.symm⟩⟩
  | ruleM h φ₀ ψ₀ d₁ =>
    exact Or.inr ⟨hS_ne, hT_ne, Or.inr (Or.inl ⟨φ₀, ψ₀, h, ⟨d₁⟩, hAnt.symm, hSuc.symm⟩)⟩
  | ruleMC h l hl ψ₀ d₁ =>
    exact Or.inr ⟨hS_ne, hT_ne, Or.inr (Or.inr ⟨l, ψ₀, h, hl, ⟨d₁⟩, hAnt.symm, hSuc.symm⟩)⟩

end ModalMULIPHelpers

/-! ### Modal Logics `M` and `MN` (Section 4.1.1) -/

section Section4_1_1

private lemma modal_deriv_M_or_N {α : Type u} {G : SequentSystem .modal}
    (hG : G = .GM ∨ G = .GMN) {S T : Sequent α .modal} (hNotProv : ¬ SequentProves G S)
    (hd : ∃ d : SequentDeriv G (S.comp T), d.isModalOrCondLast = true) :
    SequentProves G T ∨
      ∃ φ₀ ψ₀ : Form α .modal, SequentProves G ⟨{φ₀}, {ψ₀}⟩ ∧
        ((S = ⟨{φ₀.box}, 0⟩ ∧ T = ⟨0, {ψ₀.box}⟩) ∨
         (S = ⟨0, {ψ₀.box}⟩ ∧ T = ⟨{φ₀.box}, 0⟩)) := by
  have hEC : G.hasRuleEC = false := by rcases hG with rfl | rfl <;> rfl
  have hNW : G.hasRuleNW = false := by rcases hG with rfl | rfl <;> rfl
  have hE : G.hasRuleE = false := by rcases hG with rfl | rfl <;> rfl
  have hMC : G.hasRuleMC = false := by rcases hG with rfl | rfl <;> rfl
  rcases modal_deriv_nonempty_last hNotProv hd hEC hNW with
    hT | ⟨hS_ne, hT_ne, ⟨_, _, h, _⟩ | ⟨φ₀, ψ₀, _, h1, hAnt, hSuc⟩ | ⟨_, _, h, _⟩⟩
  · exact Or.inl hT
  · exfalso; rw [hE] at h; exact Bool.false_ne_true h
  · exact Or.inr ⟨φ₀, ψ₀, h1, split_box_pair hS_ne hT_ne hAnt hSuc⟩
  · exfalso; rw [hMC] at h; exact Bool.false_ne_true h

private lemma hasMULIP_of_M_or_N {α : Type u} {G : SequentSystem .modal}
    (hG : G = .GM ∨ G = .GMN) : HasMULIP (α := α) G := by
  have hM : G.hasRuleM = true := by rcases hG with rfl | rfl <;> rfl
  rw [hasMULIP_iff]
  intro S p pol
  classical
  by_cases hLower : LowerSeqULIP G S p pol
  swap
  · exact ⟨Form.bot, fun hL ↦ absurd hL hLower⟩
  by_cases hProv : SequentProves G S
  · exact ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_top hProv⟩
  by_cases hLeft : ∃ φ : Form α .modal, S = ⟨{φ.box}, 0⟩
  · obtain ⟨φ, rfl⟩ := hLeft
    have hlt : (Sequent.mk ({φ} : Multiset (Form α .modal)) 0).weight <
        (Sequent.mk ({φ.box} : Multiset (Form α .modal)) 0).weight := by
      simp [Form.weight_box]
    obtain ⟨A, hA⟩ := hLower ⟨{φ}, 0⟩ hlt
    rw [isSeqULIPFor_iff] at hA
    refine ⟨A.neg.box.neg, fun _ ↦ ?_⟩
    rw [isSeqULIPRuleFor_iff]
    refine ⟨polFree_neg_box_neg hA.1, fun d ↦ ?_, ?_, ?_⟩
    · rw [polVars_neg_box_neg, ← polVars_singleton_left_box φ d]
      exact hA.2.1 d
    · rw [comp_singleton_left]
      have hA1 : SequentProves G ⟨A ::ₘ {φ}, 0⟩ := by
        simpa [comp_singleton_left] using hA.2.2.1
      exact SequentProves.neg_left (SequentProves.ruleM hM (SequentProves.neg_right hA1))
    · intro T hT hd
      rcases modal_deriv_M_or_N hG hProv hd with
        hT_prov | ⟨φ₀, ψ₀, h1, ⟨hS, hT_eq⟩ | ⟨hS, hT_eq⟩⟩
      · exact SequentProves.weaken hT_prov ⟨0, {A.neg.box.neg}⟩
      · have hφ : φ = φ₀ :=
          Form.box.inj (Multiset.singleton_inj.mp (congrArg Sequent.antecedent hS))
        subst hφ
        subst hT_eq
        rw [Sequent.polFree_singleton_right, Form.polFree_box_iff] at hT
        have hU : (Sequent.mk 0 {ψ₀}).PolFree pol.dual p :=
          Sequent.polFree_singleton_right.mpr hT
        have h2 := hA.2.2.2 ⟨0, {ψ₀}⟩ hU (by simpa [Sequent.comp_def] using h1)
        rw [comp_singleton_right] at h2 ⊢
        exact SequentProves.neg_right (SequentProves.ruleM hM (SequentProves.neg_left h2))
      · exfalso
        have h0 : ({φ.box} : Multiset (Form α .modal)) = 0 := congrArg Sequent.antecedent hS
        exact Multiset.singleton_ne_zero φ.box h0
  · by_cases hRight : ∃ ψ : Form α .modal, S = ⟨0, {ψ.box}⟩
    · obtain ⟨ψ, rfl⟩ := hRight
      have hlt : (Sequent.mk 0 ({ψ} : Multiset (Form α .modal))).weight <
          (Sequent.mk 0 ({ψ.box} : Multiset (Form α .modal))).weight := by
        simp [Form.weight_box]
      obtain ⟨A, hA⟩ := hLower ⟨0, {ψ}⟩ hlt
      rw [isSeqULIPFor_iff] at hA
      refine ⟨A.box, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨Form.polFree_box_iff.mpr hA.1, fun d ↦ ?_, ?_, ?_⟩
      · rw [Form.polVars_box, ← polVars_singleton_right_box ψ d]
        exact hA.2.1 d
      · rw [comp_singleton_left]
        have hA1 : SequentProves G ⟨{A}, {ψ}⟩ := by
          simpa [comp_singleton_left] using hA.2.2.1
        exact SequentProves.ruleM hM hA1
      · intro T hT hd
        rcases modal_deriv_M_or_N hG hProv hd with hT_prov | ⟨φ₀, ψ₀, h1, ⟨hS, hT_eq⟩ | ⟨hS, hT_eq⟩⟩
        · exact SequentProves.weaken hT_prov ⟨0, {A.box}⟩
        · exfalso
          have h0 : (0 : Multiset (Form α .modal)) = {φ₀.box} := congrArg Sequent.antecedent hS
          exact Multiset.singleton_ne_zero φ₀.box h0.symm
        · have hψ : ψ = ψ₀ :=
            Form.box.inj (Multiset.singleton_inj.mp (congrArg Sequent.succedent hS))
          subst hψ
          subst hT_eq
          rw [Sequent.polFree_singleton_left, Polarity.dual_dual, Form.polFree_box_iff] at hT
          have hU : (Sequent.mk {φ₀} 0).PolFree pol.dual p := by
            simpa [Sequent.polFree_singleton_left, Polarity.dual_dual] using hT
          have h2 := hA.2.2.2 ⟨{φ₀}, 0⟩ hU (by simpa [Sequent.comp_def] using h1)
          rw [comp_singleton_right] at h2 ⊢
          exact SequentProves.ruleM hM (by simpa using h2)
    · refine ⟨Form.bot, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨Form.polFree_bot pol p, fun d a ha ↦ False.elim (by simp at ha), ?_, ?_⟩
      · rw [comp_singleton_left]; exact SequentProves.botL S.antecedent S.succedent
      · intro T hT hd
        rcases modal_deriv_M_or_N hG hProv hd with hT_prov | ⟨φ₀, ψ₀, _, ⟨hS, _⟩ | ⟨hS, _⟩⟩
        · exact SequentProves.weaken hT_prov ⟨0, {Form.bot}⟩
        · exact False.elim (hLeft ⟨φ₀, hS⟩)
        · exact False.elim (hRight ⟨ψ₀, hS⟩)

/-- Sequent calculus $\mathbf{GM}$ has MULIP. -/
theorem hasMULIP_GM {α : Type u} : HasMULIP (α := α) .GM :=
  hasMULIP_of_M_or_N (Or.inl rfl)

/-- Sequent calculus $\mathbf{GMN}$ has MULIP. -/
theorem hasMULIP_GMN {α : Type u} : HasMULIP (α := α) .GMN :=
  hasMULIP_of_M_or_N (Or.inr rfl)

end Section4_1_1

/-! ### Modal Logics `MC` and `K` (Section 4.1.2) -/

section Section4_1_2

private lemma modal_deriv_MC_or_K {α : Type u} {G : SequentSystem .modal}
    (hG : G = .GMC ∨ G = .GK) {S T : Sequent α .modal} (hNotProv : ¬ SequentProves G S)
    (hd : ∃ d : SequentDeriv G (S.comp T), d.isModalOrCondLast = true) :
    SequentProves G T ∨
      ∃ (l : List (Form α .modal)) (ψ₀ : Form α .modal), l ≠ [] ∧
        SequentProves G ⟨Multiset.ofList l, {ψ₀}⟩ ∧
        S.antecedent + T.antecedent = Multiset.ofList (l.map Form.box) ∧
        (∀ χ ∈ S.antecedent, ∃ φ : Form α .modal, χ = φ.box) ∧
        (∀ χ ∈ T.antecedent, ∃ φ : Form α .modal, χ = φ.box) ∧
        S.antecedent.map unbox + T.antecedent.map unbox = Multiset.ofList l ∧
        ((S.antecedent ≠ 0 ∧ S.succedent = 0 ∧ T.succedent = {ψ₀.box}) ∨
         (S.succedent = {ψ₀.box} ∧ T.antecedent ≠ 0 ∧ T.succedent = 0)) := by
  have hEC : G.hasRuleEC = false := by rcases hG with rfl | rfl <;> rfl
  have hNW : G.hasRuleNW = false := by rcases hG with rfl | rfl <;> rfl
  have hE : G.hasRuleE = false := by rcases hG with rfl | rfl <;> rfl
  have hM : G.hasRuleM = false := by rcases hG with rfl | rfl <;> rfl
  rcases modal_deriv_nonempty_last hNotProv hd hEC hNW with
    hT | ⟨hS_ne, hT_ne, ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨l, ψ₀, _, hl, hPrem, hAnt, hSuc⟩⟩
  · exact Or.inl hT
  · exfalso; rw [hE] at h; exact Bool.false_ne_true h
  · exfalso; rw [hM] at h; exact Bool.false_ne_true h
  · right
    have hBoxMem : ∀ χ ∈ S.antecedent + T.antecedent,
        ∃ φ : Form α .modal, χ = φ.box := fun χ hχ ↦ by
      rw [hAnt, Multiset.mem_coe, List.mem_map] at hχ
      obtain ⟨φ, _, rfl⟩ := hχ
      exact ⟨φ, rfl⟩
    have hAntS : ∀ χ ∈ S.antecedent, ∃ φ : Form α .modal, χ = φ.box :=
      fun χ hχ ↦ hBoxMem χ (Multiset.mem_add.mpr (Or.inl hχ))
    have hAntT : ∀ χ ∈ T.antecedent, ∃ φ : Form α .modal, χ = φ.box :=
      fun χ hχ ↦ hBoxMem χ (Multiset.mem_add.mpr (Or.inr hχ))
    have hUnbox : S.antecedent.map unbox + T.antecedent.map unbox = Multiset.ofList l := by
      have hm := congrArg (Multiset.map unbox) hAnt
      have hr : (Multiset.ofList (l.map Form.box)).map unbox = Multiset.ofList l := by
        change ((Multiset.ofList l).map Form.box).map unbox = Multiset.ofList l
        exact map_unbox_map_box (Multiset.ofList l)
      simpa [Multiset.map_add, hr] using hm
    refine ⟨l, ψ₀, hl, hPrem, hAnt, hAntS, hAntT, hUnbox, ?_⟩
    rcases add_eq_singleton hSuc with ⟨hSs, hTs⟩ | ⟨hSs, hTs⟩
    · right
      refine ⟨hSs, ?_, hTs⟩
      rcases hT_ne with h | h
      · exact h
      · exact False.elim (h hTs)
    · left
      refine ⟨?_, hSs, hTs⟩
      rcases hS_ne with h | h
      · exact h
      · exact False.elim (h hSs)

private lemma hasMULIP_of_MC_or_K {α : Type u} {G : SequentSystem .modal}
    (hG : G = .GMC ∨ G = .GK) : HasMULIP (α := α) G := by
  have hMC : G.hasRuleMC = true := by rcases hG with rfl | rfl <;> rfl
  rw [hasMULIP_iff]
  intro S p pol
  classical
  by_cases hLower : LowerSeqULIP G S p pol
  swap
  · exact ⟨Form.bot, fun hL ↦ absurd hL hLower⟩
  by_cases hProv : SequentProves G S
  · exact ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_top hProv⟩
  rcases S with ⟨Γ, Δ⟩
  by_cases hCase1 : (∀ χ ∈ Γ, ∃ φ : Form α .modal, χ = φ.box) ∧ Γ ≠ 0 ∧ Δ = 0
  · obtain ⟨hAntS, hAntNe, rfl⟩ := hCase1
    have hUnboxNe : Γ.map unbox ≠ 0 := fun h0 ↦
      hAntNe (by rw [← map_box_map_unbox_eq hAntS, h0, Multiset.map_zero])
    let S' : Sequent α .modal := ⟨Γ.map unbox, 0⟩
    have hlt : S'.weight < (Sequent.mk Γ 0).weight := by
      have hw := Sequent.weight_modal_box_lt (α := α) (Γ := Γ.map unbox) (Δ := 0)
        (Γ₀ := 0) (Λ := 0) (Or.inl hUnboxNe)
      simp only [add_zero, Multiset.map_zero] at hw
      rwa [map_box_map_unbox_eq hAntS] at hw
    obtain ⟨A, hA⟩ := hLower S' hlt
    rw [isSeqULIPFor_iff] at hA
    refine ⟨A.neg.box.neg, fun _ ↦ ?_⟩
    rw [isSeqULIPRuleFor_iff]
    refine ⟨polFree_neg_box_neg hA.1, fun d ↦ ?_, ?_, ?_⟩
    · rw [polVars_neg_box_neg, ← polVars_unbox_left hAntS d]
      exact hA.2.1 d
    · rw [comp_singleton_left]
      have hA1 : SequentProves G ⟨Γ.map unbox, {A.neg}⟩ :=
        SequentProves.neg_right (by simpa [S', comp_singleton_left] using hA.2.2.1)
      let l := (Γ.map unbox).toList
      have hl : l ≠ [] := fun h0 ↦ hUnboxNe (by simpa [l] using congrArg Multiset.ofList h0)
      have hmc := SequentProves.ruleMC hMC l hl (by simpa [l] using hA1)
      have hmap : Multiset.ofList (l.map Form.box) = Γ := by
        change (Multiset.ofList l).map Form.box = Γ
        rw [show Multiset.ofList l = Γ.map unbox by simp [l], map_box_map_unbox_eq hAntS]
      rw [hmap] at hmc
      exact SequentProves.neg_left hmc
    · intro T hT hd
      rcases modal_deriv_MC_or_K hG hProv hd with
        hT_prov | ⟨l, ψ₀, _, hPrem, _, _, hAntT, hUnbox, hSides⟩
      · exact SequentProves.weaken hT_prov ⟨0, {A.neg.box.neg}⟩
      · rcases T with ⟨ΓT, ΔT⟩
        dsimp only at hT hAntT hUnbox hSides
        rcases hSides with ⟨_, _, rfl⟩ | ⟨hSsuc, _, _⟩
        swap
        · exfalso; exact Multiset.singleton_ne_zero ψ₀.box hSsuc.symm
        have hTfree : (Sequent.mk ΓT {ψ₀.box}).PolFree pol.dual p := hT
        rw [Sequent.polFree_iff] at hTfree
        have hψfree : ψ₀.PolFree pol.dual p :=
          Form.polFree_box_iff.mp (hTfree.2 ψ₀.box (Multiset.mem_singleton_self _))
        let U : Sequent α .modal := ⟨ΓT.map unbox, {ψ₀}⟩
        have hU : U.PolFree pol.dual p :=
          polFree_unbox_antecedent hT hAntT fun χ hχ ↦ by
            rcases Multiset.mem_singleton.mp hχ with rfl; exact hψfree
        have hComp : S'.comp U = ⟨Multiset.ofList l, {ψ₀}⟩ :=
          Sequent.ext (by simpa [S', U] using hUnbox) (by simp [S', U])
        have h2 := hA.2.2.2 U hU (hComp ▸ hPrem)
        rw [comp_singleton_right] at h2
        have hneg : SequentProves G ⟨A.neg ::ₘ ΓT.map unbox, {ψ₀}⟩ :=
          SequentProves.neg_left (by simpa [U] using h2)
        let l' := A.neg :: (ΓT.map unbox).toList
        have hl' : l' ≠ [] := List.cons_ne_nil _ _
        have hPrem' : SequentProves G ⟨Multiset.ofList l', {ψ₀}⟩ := by
          simpa [l', ← Multiset.cons_coe] using hneg
        have hmc := SequentProves.ruleMC hMC l' hl' hPrem'
        have hmap' : Multiset.ofList (l'.map Form.box) = A.neg.box ::ₘ ΓT := by
          change A.neg.box ::ₘ (Multiset.ofList (ΓT.map unbox).toList).map Form.box =
            A.neg.box ::ₘ ΓT
          rw [Multiset.coe_toList, map_box_map_unbox_eq hAntT]
        rw [hmap'] at hmc
        rw [comp_singleton_right]
        exact SequentProves.neg_right hmc
  · by_cases hCase2 :
        (∀ χ ∈ Γ, ∃ φ : Form α .modal, χ = φ.box) ∧
          ∃ ψ : Form α .modal, Δ = {ψ.box}
    · obtain ⟨hAntS, ψ, rfl⟩ := hCase2
      let S'' : Sequent α .modal := ⟨Γ.map unbox, {ψ}⟩
      have hlt : S''.weight < (Sequent.mk Γ {ψ.box}).weight := by
        have hw := Sequent.weight_modal_box_lt (α := α) (Γ := Γ.map unbox) (Δ := {ψ})
          (Γ₀ := 0) (Λ := 0) (Or.inr (Multiset.singleton_ne_zero ψ))
        simp only [add_zero, Multiset.map_singleton] at hw
        rwa [map_box_map_unbox_eq hAntS] at hw
      obtain ⟨A, hA⟩ := hLower S'' hlt
      rw [isSeqULIPFor_iff] at hA
      refine ⟨A.box, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨Form.polFree_box_iff.mpr hA.1, fun d ↦ ?_, ?_, ?_⟩
      · rw [Form.polVars_box, ← polVars_unbox_both hAntS ψ d]
        exact hA.2.1 d
      · rw [comp_singleton_left]
        let l := A :: (Γ.map unbox).toList
        have hl : l ≠ [] := List.cons_ne_nil _ _
        have hA1 : SequentProves G ⟨Multiset.ofList l, {ψ}⟩ := by
          simpa [S'', comp_singleton_left, l, ← Multiset.cons_coe] using hA.2.2.1
        have hmc := SequentProves.ruleMC hMC l hl hA1
        have hmap : Multiset.ofList (l.map Form.box) = A.box ::ₘ Γ := by
          change A.box ::ₘ (Multiset.ofList (Γ.map unbox).toList).map Form.box = A.box ::ₘ Γ
          rw [Multiset.coe_toList, map_box_map_unbox_eq hAntS]
        rwa [hmap] at hmc
      · intro T hT hd
        rcases modal_deriv_MC_or_K hG hProv hd with
          hT_prov | ⟨l, ψ₀, _, hPrem, _, _, hAntT, hUnbox, hSides⟩
        · exact SequentProves.weaken hT_prov ⟨0, {A.box}⟩
        · rcases T with ⟨ΓT, ΔT⟩
          dsimp only at hT hAntT hUnbox hSides
          rcases hSides with ⟨_, hSsuc, _⟩ | ⟨hSsuc, hTantNe, rfl⟩
          · exfalso; exact Multiset.singleton_ne_zero ψ.box hSsuc
          have hψ : ψ = ψ₀ := Form.box.inj (Multiset.singleton_inj.mp hSsuc)
          subst hψ
          let U : Sequent α .modal := ⟨ΓT.map unbox, 0⟩
          have hU : U.PolFree pol.dual p :=
            polFree_unbox_antecedent hT hAntT fun _ h ↦ False.elim (Multiset.notMem_zero _ h)
          have hComp : S''.comp U = ⟨Multiset.ofList l, {ψ}⟩ :=
            Sequent.ext (by simpa [S'', U] using hUnbox) (by simp [S'', U])
          have h2 := hA.2.2.2 U hU (hComp ▸ hPrem)
          have hUnboxTNe : ΓT.map unbox ≠ 0 := fun h0 ↦
            hTantNe (by rw [← map_box_map_unbox_eq hAntT, h0, Multiset.map_zero])
          let l' := (ΓT.map unbox).toList
          have hl' : l' ≠ [] := fun h0 ↦
            hUnboxTNe (by simpa [l'] using congrArg Multiset.ofList h0)
          have hPrem' : SequentProves G ⟨Multiset.ofList l', {A}⟩ := by
            simpa [U, comp_singleton_right, l'] using h2
          have hmc := SequentProves.ruleMC hMC l' hl' hPrem'
          have hmap' : Multiset.ofList (l'.map Form.box) = ΓT := by
            change (Multiset.ofList (ΓT.map unbox).toList).map Form.box = ΓT
            rw [Multiset.coe_toList, map_box_map_unbox_eq hAntT]
          rw [hmap'] at hmc
          rwa [comp_singleton_right]
    · refine ⟨Form.bot, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨Form.polFree_bot pol p, fun d a ha ↦ False.elim (by simp at ha), ?_, ?_⟩
      · rw [comp_singleton_left]; exact SequentProves.botL Γ Δ
      · intro T hT hd
        rcases modal_deriv_MC_or_K hG hProv hd with
          hT_prov | ⟨_, ψ₀, _, _, _, hAntS, _, _, ⟨hSne, hS0, _⟩ | ⟨hSsuc, _, _⟩⟩
        · exact SequentProves.weaken hT_prov ⟨0, {Form.bot}⟩
        · exact False.elim (hCase1 ⟨hAntS, hSne, hS0⟩)
        · exact False.elim (hCase2 ⟨hAntS, ψ₀, hSsuc⟩)

/-- Sequent calculus $\mathbf{GMC}$ has MULIP. -/
theorem hasMULIP_GMC {α : Type u} : HasMULIP (α := α) .GMC :=
  hasMULIP_of_MC_or_K (Or.inl rfl)

/-- Sequent calculus $\mathbf{GK}$ has MULIP. -/
theorem hasMULIP_GK {α : Type u} : HasMULIP (α := α) .GK :=
  hasMULIP_of_MC_or_K (Or.inr rfl)

end Section4_1_2

/-! ### Modal Logics `E` and `EN` (Section 4.1.3) -/

section Section4_1_3

private lemma modal_deriv_E_or_N {α : Type u} {G : SequentSystem .modal}
    (hG : G = .GE ∨ G = .GEN) {S T : Sequent α .modal} (hNotProv : ¬ SequentProves G S)
    (hd : ∃ d : SequentDeriv G (S.comp T), d.isModalOrCondLast = true) :
    SequentProves G T ∨
      ∃ φ₀ ψ₀ : Form α .modal, SequentProves G ⟨{φ₀}, {ψ₀}⟩ ∧ SequentProves G ⟨{ψ₀}, {φ₀}⟩ ∧
        ((S = ⟨{φ₀.box}, 0⟩ ∧ T = ⟨0, {ψ₀.box}⟩) ∨
         (S = ⟨0, {ψ₀.box}⟩ ∧ T = ⟨{φ₀.box}, 0⟩)) := by
  have hEC : G.hasRuleEC = false := by rcases hG with rfl | rfl <;> rfl
  have hNW : G.hasRuleNW = false := by rcases hG with rfl | rfl <;> rfl
  have hM : G.hasRuleM = false := by rcases hG with rfl | rfl <;> rfl
  have hMC : G.hasRuleMC = false := by rcases hG with rfl | rfl <;> rfl
  rcases modal_deriv_nonempty_last hNotProv hd hEC hNW with
    hT | ⟨hS_ne, hT_ne, ⟨φ₀, ψ₀, _, h1, h2, hAnt, hSuc⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩⟩
  · exact Or.inl hT
  · exact Or.inr ⟨φ₀, ψ₀, h1, h2, split_box_pair hS_ne hT_ne hAnt hSuc⟩
  · exfalso; rw [hM] at h; exact Bool.false_ne_true h
  · exfalso; rw [hMC] at h; exact Bool.false_ne_true h

private lemma hasMULIP_of_E_or_N {α : Type u} {G : SequentSystem .modal}
    (hG : G = .GE ∨ G = .GEN) : HasMULIP (α := α) G := by
  have hE : G.hasRuleE = true := by rcases hG with rfl | rfl <;> rfl
  rw [hasMULIP_iff]
  intro S p pol
  classical
  by_cases hLower : LowerSeqULIP G S p pol
  swap
  · exact ⟨Form.bot, fun hL ↦ absurd hL hLower⟩
  by_cases hProv : SequentProves G S
  · exact ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_top hProv⟩
  by_cases hLeft : ∃ φ : Form α .modal, S = ⟨{φ.box}, 0⟩
  · obtain ⟨φ, rfl⟩ := hLeft
    have hlt : (Sequent.mk ({φ} : Multiset (Form α .modal)) 0).weight <
        (Sequent.mk ({φ.box} : Multiset (Form α .modal)) 0).weight := by
      simp [Form.weight_box]
    obtain ⟨A, hA⟩ := hLower ⟨{φ}, 0⟩ hlt
    rw [isSeqULIPFor_iff] at hA
    have hφNeg : SequentProves G ⟨{φ}, {A.neg}⟩ :=
      SequentProves.neg_right (by simpa [comp_singleton_left] using hA.2.2.1)
    by_cases hEquiv : SequentProves G ⟨{A.neg}, {φ}⟩
    · refine ⟨A.neg.box.neg, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨polFree_neg_box_neg hA.1, fun d ↦ ?_, ?_, ?_⟩
      · rw [polVars_neg_box_neg, ← polVars_singleton_left_box φ d]
        exact hA.2.1 d
      · rw [comp_singleton_left]
        exact SequentProves.neg_left (SequentProves.ruleE hE hφNeg hEquiv)
      · intro T hT hd
        rcases modal_deriv_E_or_N hG hProv hd with
          hT_prov | ⟨φ₀, ψ₀, h1, h2, ⟨hS, hT_eq⟩ | ⟨hS, hT_eq⟩⟩
        · exact SequentProves.weaken hT_prov ⟨0, {A.neg.box.neg}⟩
        · have hφ : φ = φ₀ :=
            Form.box.inj (Multiset.singleton_inj.mp (congrArg Sequent.antecedent hS))
          subst hφ
          subst hT_eq
          rw [Sequent.polFree_singleton_right, Form.polFree_box_iff] at hT
          have hU : (Sequent.mk 0 {ψ₀}).PolFree pol.dual p :=
            Sequent.polFree_singleton_right.mpr hT
          have hA2 := hA.2.2.2 ⟨0, {ψ₀}⟩ hU (by simpa [Sequent.comp_def] using h1)
          have hNegψ : SequentProves G ⟨{A.neg}, {ψ₀}⟩ :=
            SequentProves.neg_left (by simpa [comp_singleton_right] using hA2)
          have hψNeg : SequentProves G ⟨{ψ₀}, {A.neg}⟩ :=
            SequentProves.cut_singleton h2 hφNeg
          rw [comp_singleton_right]
          exact SequentProves.neg_right (SequentProves.ruleE hE hNegψ hψNeg)
        · exfalso
          have h0 : ({φ.box} : Multiset (Form α .modal)) = 0 := congrArg Sequent.antecedent hS
          exact Multiset.singleton_ne_zero φ.box h0
    · refine ⟨Form.bot, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨Form.polFree_bot pol p, fun d a ha ↦ False.elim (by simp at ha), ?_, ?_⟩
      · rw [comp_singleton_left]; exact SequentProves.botL {φ.box} 0
      · intro T hT hd
        rcases modal_deriv_E_or_N hG hProv hd with
          hT_prov | ⟨φ₀, ψ₀, h1, h2, ⟨hS, hT_eq⟩ | ⟨hS, _⟩⟩
        · exact SequentProves.weaken hT_prov ⟨0, {Form.bot}⟩
        · exfalso
          have hφ : φ = φ₀ :=
            Form.box.inj (Multiset.singleton_inj.mp (congrArg Sequent.antecedent hS))
          subst hφ
          subst hT_eq
          rw [Sequent.polFree_singleton_right, Form.polFree_box_iff] at hT
          have hU : (Sequent.mk 0 {ψ₀}).PolFree pol.dual p :=
            Sequent.polFree_singleton_right.mpr hT
          have hA2 := hA.2.2.2 ⟨0, {ψ₀}⟩ hU (by simpa [Sequent.comp_def] using h1)
          have hNegψ : SequentProves G ⟨{A.neg}, {ψ₀}⟩ :=
            SequentProves.neg_left (by simpa [comp_singleton_right] using hA2)
          exact hEquiv (SequentProves.cut_singleton hNegψ h2)
        · exfalso
          have h0 : ({φ.box} : Multiset (Form α .modal)) = 0 := congrArg Sequent.antecedent hS
          exact Multiset.singleton_ne_zero φ.box h0
  · by_cases hRight : ∃ ψ : Form α .modal, S = ⟨0, {ψ.box}⟩
    · obtain ⟨ψ, rfl⟩ := hRight
      have hlt : (Sequent.mk 0 ({ψ} : Multiset (Form α .modal))).weight <
          (Sequent.mk 0 ({ψ.box} : Multiset (Form α .modal))).weight := by
        simp [Form.weight_box]
      obtain ⟨A, hA⟩ := hLower ⟨0, {ψ}⟩ hlt
      rw [isSeqULIPFor_iff] at hA
      have hAψ : SequentProves G ⟨{A}, {ψ}⟩ := by
        simpa [comp_singleton_left] using hA.2.2.1
      by_cases hEquiv : SequentProves G ⟨{ψ}, {A}⟩
      · refine ⟨A.box, fun _ ↦ ?_⟩
        rw [isSeqULIPRuleFor_iff]
        refine ⟨Form.polFree_box_iff.mpr hA.1, fun d ↦ ?_, ?_, ?_⟩
        · rw [Form.polVars_box, ← polVars_singleton_right_box ψ d]
          exact hA.2.1 d
        · rw [comp_singleton_left]
          exact SequentProves.ruleE hE hAψ hEquiv
        · intro T hT hd
          rcases modal_deriv_E_or_N hG hProv hd with
            hT_prov | ⟨φ₀, ψ₀, h1, h2, ⟨hS, _⟩ | ⟨hS, hT_eq⟩⟩
          · exact SequentProves.weaken hT_prov ⟨0, {A.box}⟩
          · exfalso
            have h0 : (0 : Multiset (Form α .modal)) = {φ₀.box} := congrArg Sequent.antecedent hS
            exact Multiset.singleton_ne_zero φ₀.box h0.symm
          · have hψ : ψ = ψ₀ :=
              Form.box.inj (Multiset.singleton_inj.mp (congrArg Sequent.succedent hS))
            subst hψ
            subst hT_eq
            rw [Sequent.polFree_singleton_left, Polarity.dual_dual, Form.polFree_box_iff] at hT
            have hU : (Sequent.mk {φ₀} 0).PolFree pol.dual p := by
              simpa [Sequent.polFree_singleton_left, Polarity.dual_dual] using hT
            have hA2 : SequentProves G ⟨{φ₀}, {A}⟩ := by
              simpa [comp_singleton_right] using hA.2.2.2 ⟨{φ₀}, 0⟩ hU
                (by simpa [Sequent.comp_def] using h1)
            have hAφ : SequentProves G ⟨{A}, {φ₀}⟩ := SequentProves.cut_singleton hAψ h2
            rw [comp_singleton_right]
            exact SequentProves.ruleE hE hA2 hAφ
      · refine ⟨Form.bot, fun _ ↦ ?_⟩
        rw [isSeqULIPRuleFor_iff]
        refine ⟨Form.polFree_bot pol p, fun d a ha ↦ False.elim (by simp at ha), ?_, ?_⟩
        · rw [comp_singleton_left]; exact SequentProves.botL 0 {ψ.box}
        · intro T hT hd
          rcases modal_deriv_E_or_N hG hProv hd with
            hT_prov | ⟨φ₀, ψ₀, h1, h2, ⟨hS, _⟩ | ⟨hS, hT_eq⟩⟩
          · exact SequentProves.weaken hT_prov ⟨0, {Form.bot}⟩
          · exfalso
            have h0 : (0 : Multiset (Form α .modal)) = {φ₀.box} := congrArg Sequent.antecedent hS
            exact Multiset.singleton_ne_zero φ₀.box h0.symm
          · exfalso
            have hψ : ψ = ψ₀ :=
              Form.box.inj (Multiset.singleton_inj.mp (congrArg Sequent.succedent hS))
            subst hψ
            subst hT_eq
            rw [Sequent.polFree_singleton_left, Polarity.dual_dual, Form.polFree_box_iff] at hT
            have hU : (Sequent.mk {φ₀} 0).PolFree pol.dual p := by
              simpa [Sequent.polFree_singleton_left, Polarity.dual_dual] using hT
            have hA2 : SequentProves G ⟨{φ₀}, {A}⟩ := by
              simpa [comp_singleton_right] using hA.2.2.2 ⟨{φ₀}, 0⟩ hU
                (by simpa [Sequent.comp_def] using h1)
            exact hEquiv (SequentProves.cut_singleton h2 hA2)
    · refine ⟨Form.bot, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨Form.polFree_bot pol p, fun d a ha ↦ False.elim (by simp at ha), ?_, ?_⟩
      · rw [comp_singleton_left]; exact SequentProves.botL S.antecedent S.succedent
      · intro T hT hd
        rcases modal_deriv_E_or_N hG hProv hd with
          hT_prov | ⟨φ₀, ψ₀, _, _, ⟨hS, _⟩ | ⟨hS, _⟩⟩
        · exact SequentProves.weaken hT_prov ⟨0, {Form.bot}⟩
        · exact False.elim (hLeft ⟨φ₀, hS⟩)
        · exact False.elim (hRight ⟨ψ₀, hS⟩)

/-- Sequent calculus $\mathbf{GE}$ has MULIP. -/
theorem hasMULIP_GE {α : Type u} : HasMULIP (α := α) .GE :=
  hasMULIP_of_E_or_N (Or.inl rfl)

/-- Sequent calculus $\mathbf{GEN}$ has MULIP. -/
theorem hasMULIP_GEN {α : Type u} : HasMULIP (α := α) .GEN :=
  hasMULIP_of_E_or_N (Or.inr rfl)

end Section4_1_3

/-! ### Sequent and Logic Interpolation for Modal Logics (Section 4.1 Theorem) -/

section ModalTheorem

/-- Every `G3W`-based modal sequent calculus ($\mathbf{GE}$, $\mathbf{GEN}$, $\mathbf{GM}$,
$\mathbf{GMN}$, $\mathbf{GMC}$, $\mathbf{GK}$) has sequent ULIP. -/
theorem hasSeqULIP_modal {α : Type u} {G : SequentSystem .modal}
    (hG : G.hasWeakening = true) : HasSeqULIP (α := α) G := by
  cases G with
  | GE => exact hasSeqULIP_of_hasMULIP hG hasMULIP_GE
  | GEN => exact hasSeqULIP_of_hasMULIP hG hasMULIP_GEN
  | GM => exact hasSeqULIP_of_hasMULIP hG hasMULIP_GM
  | GMN => exact hasSeqULIP_of_hasMULIP hG hasMULIP_GMN
  | GMC => exact hasSeqULIP_of_hasMULIP hG hasMULIP_GMC
  | GK => exact hasSeqULIP_of_hasMULIP hG hasMULIP_GK
  | GEC | GECN => simp at hG

/-- Every basic modal logic `L` with `L.hasC = false ∨ L.hasM = true` (i.e., `E`, `EN`, `M`,
`MN`, `MC`, `K`) has the uniform Lyndon interpolation property (ULIP). -/
theorem hasULIP_modal {α : Type u} {L : ModalLogic}
    (hL : L.hasC = false ∨ L.hasM = true) :
    HasULIP (ModalHilbertSet L : Set (Form α .modal)) := by
  cases L with
  | E => exact (hasSeqULIP_iff_hasULIP_modal .GE).mp (hasSeqULIP_modal rfl)
  | EN => exact (hasSeqULIP_iff_hasULIP_modal .GEN).mp (hasSeqULIP_modal rfl)
  | M => exact (hasSeqULIP_iff_hasULIP_modal .GM).mp (hasSeqULIP_modal rfl)
  | MN => exact (hasSeqULIP_iff_hasULIP_modal .GMN).mp (hasSeqULIP_modal rfl)
  | MC => exact (hasSeqULIP_iff_hasULIP_modal .GMC).mp (hasSeqULIP_modal rfl)
  | K => exact (hasSeqULIP_iff_hasULIP_modal .GK).mp (hasSeqULIP_modal rfl)
  | EC | ECN => simp at hL

/-- Modal logic $\mathsf{E}$ has ULIP. -/
theorem hasULIP_modal_E {α : Type u} :
    HasULIP (ModalHilbertSet .E : Set (Form α .modal)) :=
  hasULIP_modal (Or.inl rfl)

/-- Modal logic $\mathsf{EN}$ has ULIP. -/
theorem hasULIP_modal_EN {α : Type u} :
    HasULIP (ModalHilbertSet .EN : Set (Form α .modal)) :=
  hasULIP_modal (Or.inl rfl)

/-- Modal logic $\mathsf{M}$ has ULIP. -/
theorem hasULIP_modal_M {α : Type u} :
    HasULIP (ModalHilbertSet .M : Set (Form α .modal)) :=
  hasULIP_modal (Or.inr rfl)

/-- Modal logic $\mathsf{MN}$ has ULIP. -/
theorem hasULIP_modal_MN {α : Type u} :
    HasULIP (ModalHilbertSet .MN : Set (Form α .modal)) :=
  hasULIP_modal (Or.inr rfl)

/-- Modal logic $\mathsf{MC}$ has ULIP. -/
theorem hasULIP_modal_MC {α : Type u} :
    HasULIP (ModalHilbertSet .MC : Set (Form α .modal)) :=
  hasULIP_modal (Or.inr rfl)

/-- Modal logic $\mathsf{K}$ has ULIP. -/
theorem hasULIP_modal_K {α : Type u} :
    HasULIP (ModalHilbertSet .K : Set (Form α .modal)) :=
  hasULIP_modal (Or.inr rfl)

/-- Every basic modal logic `L` among `E`, `EN`, `M`, `MN`, `MC`, `K` has uniform interpolation
(UIP). -/
theorem hasUIP_modal {α : Type u} {L : ModalLogic}
    (hL : L.hasC = false ∨ L.hasM = true) :
    HasUIP (ModalHilbertSet L : Set (Form α .modal)) :=
  (hasULIP_modal hL).hasUIP (isLogic_modalHilbertSet L)

/-- Every `G3W`-based modal sequent calculus ($\mathbf{GE}$, $\mathbf{GEN}$, $\mathbf{GM}$,
$\mathbf{GMN}$, $\mathbf{GMC}$, $\mathbf{GK}$) has sequent UIP. -/
theorem hasSeqUIP_modal {α : Type u} {G : SequentSystem .modal}
    (hG : G.hasWeakening = true) : HasSeqUIP (α := α) G := by
  refine (hasSeqUIP_iff_hasUIP_modal G).mpr (hasUIP_modal ?_)
  cases G <;> simp_all

/-- Every basic modal logic `L` among `E`, `EN`, `M`, `MN`, `MC`, `K` has Lyndon interpolation
(LIP). -/
theorem hasLIP_modal {α : Type u} {L : ModalLogic}
    (hL : L.hasC = false ∨ L.hasM = true) :
    HasLIP (ModalHilbertSet L : Set (Form α .modal)) :=
  (hasULIP_modal hL).hasLIP (isLogic_modalHilbertSet L)

/-- Every basic modal logic `L` among `E`, `EN`, `M`, `MN`, `MC`, `K` has Craig interpolation
(CIP). -/
theorem hasCIP_modal {α : Type u} {L : ModalLogic}
    (hL : L.hasC = false ∨ L.hasM = true) :
    HasCIP (ModalHilbertSet L : Set (Form α .modal)) :=
  (hasLIP_modal hL).hasCIP

end ModalTheorem

end Papers.arxiv_2208_05202
