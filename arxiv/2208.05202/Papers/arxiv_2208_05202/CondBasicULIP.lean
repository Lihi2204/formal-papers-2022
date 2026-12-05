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
# Uniform Lyndon Interpolation for Basic Non-normal Conditional Logics

Formalization of Sections 4.1.4–4.1.6 and the Section 4.1 main theorem for the basic non-normal
conditional logics $\mathsf{CE}$, $\mathsf{CEN}$, $\mathsf{CM}$, $\mathsf{CMN}$, $\mathsf{CMC}$,
and $\mathsf{CK}$ from Akbar Tabatabai, Iemhoff, and Jalali (arXiv:2208.05202), proved under
standard Lean axioms.

## Main declarations

- Modal uniform Lyndon interpolation (MULIP) for conditional calculi:
  `hasMULIP_GCE`, `hasMULIP_GCEN`, `hasMULIP_GCM`, `hasMULIP_GCMN`, `hasMULIP_GCMC`,
  `hasMULIP_GCK`.
- Sequent-level ULIP for basic conditional calculi: `hasSeqULIP_cond_basic`.
- Logic-level ULIP, UIP, LIP, and CIP for $\mathsf{CE}$, $\mathsf{CEN}$, $\mathsf{CM}$,
  $\mathsf{CMN}$, $\mathsf{CMC}$, and $\mathsf{CK}$:
  `hasULIP_cond_CE`, `hasULIP_cond_CEN`, `hasULIP_cond_CM`, `hasULIP_cond_CMN`,
  `hasULIP_cond_CMC`, `hasULIP_cond_CK`, together with `hasUIP_cond_*`, `hasLIP_cond_*`, and
  `hasCIP_cond_*`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 4.1.4: MULIP for `GCE` and `GCEN`.
- Section 4.1.5: MULIP for `GCM` and `GCMN`.
- Section 4.1.6: MULIP for `GCMC` and `GCK`.
- Section 4.1: ULIP, UIP, LIP, and CIP for `CE`, `CEN`, `CM`, `CMN`,
  `CMC`, and `CK`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2208_05202

/-! ### Shared Lower-Interpolant and Sequent Helpers -/

section SharedHelpers

private noncomputable def ap {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    (T : Sequent α k) (hT : T.weight < S.weight) : Form α k :=
  (lowerSeqULIP_iff.mp hLower T hT).choose

private lemma ap_spec {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    (T : Sequent α k) (hT : T.weight < S.weight) :
    IsSeqULIPFor G T p pol (ap hLower T hT) :=
  (lowerSeqULIP_iff.mp hLower T hT).choose_spec

private lemma ap_polFree {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    (T : Sequent α k) (hT : T.weight < S.weight) :
    (ap hLower T hT).PolFree pol p :=
  (isSeqULIPFor_iff.mp (ap_spec hLower T hT)).1

private lemma ap_polVars_subset {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    (T : Sequent α k) (hT : T.weight < S.weight) (d : Polarity) :
    (ap hLower T hT).polVars d ⊆ T.polVars d :=
  (isSeqULIPFor_iff.mp (ap_spec hLower T hT)).2.1 d

private lemma ap_proves_comp {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    (T : Sequent α k) (hT : T.weight < S.weight) :
    SequentProves G (T.comp ⟨{ap hLower T hT}, 0⟩) :=
  (isSeqULIPFor_iff.mp (ap_spec hLower T hT)).2.2.1

private lemma ap_adjoint {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    (T : Sequent α k) (hT : T.weight < S.weight) {U : Sequent α k}
    (hU : U.PolFree pol.dual p) (hTU : SequentProves G (T.comp U)) :
    SequentProves G (U.comp ⟨0, {ap hLower T hT}⟩) :=
  (isSeqULIPFor_iff.mp (ap_spec hLower T hT)).2.2.2 U hU hTU

private lemma comp_singleton_left {α : Type u} {k : LogicKind} (S : Sequent α k)
    (F : Form α k) : S.comp ⟨{F}, 0⟩ = ⟨F ::ₘ S.antecedent, S.succedent⟩ :=
  Sequent.ext (by rw [Sequent.comp_antecedent, add_comm, Multiset.singleton_add])
    (by simp)

private lemma comp_singleton_right {α : Type u} {k : LogicKind} (T : Sequent α k)
    (F : Form α k) : T.comp ⟨0, {F}⟩ = ⟨T.antecedent, F ::ₘ T.succedent⟩ :=
  Sequent.ext (by simp)
    (by rw [Sequent.comp_succedent, add_comm, Multiset.singleton_add])

private lemma ap_singleton_left_proves_neg {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    {φ : Form α k} (hT : (Sequent.mk {φ} 0).weight < S.weight) :
    SequentProves G ⟨{φ}, {(ap hLower ⟨{φ}, 0⟩ hT).neg}⟩ :=
  SequentProves.neg_right (by simpa [comp_singleton_left] using ap_proves_comp hLower ⟨{φ}, 0⟩ hT)

private lemma ap_singleton_left_adjoint_neg {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    {φ ψ : Form α k} (hT : (Sequent.mk {φ} 0).weight < S.weight)
    (hψ : ψ.PolFree pol.dual p) (hProv : SequentProves G ⟨{φ}, {ψ}⟩) :
    SequentProves G ⟨{(ap hLower ⟨{φ}, 0⟩ hT).neg}, {ψ}⟩ := by
  have hadj := ap_adjoint hLower ⟨{φ}, 0⟩ hT (U := ⟨0, {ψ}⟩)
    (by simpa [Sequent.polFree_singleton_right] using hψ) (by simpa [Sequent.comp_def] using hProv)
  rw [comp_singleton_right] at hadj
  exact SequentProves.neg_left hadj

private lemma ap_singleton_right_proves {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    {ψ : Form α k} (hT : (Sequent.mk 0 {ψ}).weight < S.weight) :
    SequentProves G ⟨{ap hLower ⟨0, {ψ}⟩ hT}, {ψ}⟩ := by
  simpa [Sequent.comp_def] using ap_proves_comp hLower ⟨0, {ψ}⟩ hT

private lemma ap_singleton_right_adjoint {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} {p : α} {pol : Polarity} (hLower : LowerSeqULIP G S p pol)
    {φ ψ : Form α k} (hT : (Sequent.mk 0 {ψ}).weight < S.weight)
    (hφ : φ.PolFree pol p) (hProv : SequentProves G ⟨{φ}, {ψ}⟩) :
    SequentProves G ⟨{φ}, {ap hLower ⟨0, {ψ}⟩ hT}⟩ := by
  have hU : (Sequent.mk {φ} 0).PolFree pol.dual p := by
    simpa [Sequent.polFree_singleton_left, Polarity.dual_dual] using hφ
  simpa [Sequent.comp_def] using
    ap_adjoint hLower ⟨0, {ψ}⟩ hT hU (by simpa [Sequent.comp_def] using hProv)

private lemma polVars_singleton_left {α : Type u} {k : LogicKind} (d : Polarity) (φ : Form α k) :
    (Sequent.mk {φ} 0).polVars d = φ.polVars d.dual := by
  ext a; simp [Sequent.mem_polVars_iff]

private lemma polVars_singleton_right {α : Type u} {k : LogicKind} (d : Polarity) (ψ : Form α k) :
    (Sequent.mk 0 {ψ}).polVars d = ψ.polVars d := by
  ext a; simp [Sequent.mem_polVars_iff]

private lemma multiset_add_eq_singleton {β : Type u} {A B : Multiset β} {x : β}
    (h : A + B = {x}) : (A = {x} ∧ B = 0) ∨ (A = 0 ∧ B = {x}) := by
  have hcard : A.card + B.card = 1 := by
    simpa [Multiset.card_add, Multiset.card_singleton] using congrArg Multiset.card h
  rcases (by omega : B.card = 0 ∨ A.card = 0) with hB | hA
  · have hB0 := Multiset.card_eq_zero.mp hB; subst hB0; exact Or.inl ⟨by simpa using h, rfl⟩
  · have hA0 := Multiset.card_eq_zero.mp hA; subst hA0; exact Or.inr ⟨rfl, by simpa using h⟩

private lemma isSeqULIPRuleFor_top_of_proves {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop} {S : Sequent α k} {p : α}
    {pol : Polarity} (hS : SequentProves G S) :
    IsSeqULIPRuleFor G R S p pol Form.top := by
  rw [isSeqULIPRuleFor_iff]
  refine ⟨Form.polFree_top pol p, fun d a ha ↦ False.elim (by simp at ha),
    SequentProves.weaken hS ⟨{Form.top}, 0⟩, fun U _ _ ↦ ?_⟩
  rw [comp_singleton_right]
  exact SequentProves.top_right U.antecedent U.succedent

private lemma isSeqULIPRuleFor_bot_of_contra {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop} {S : Sequent α k} {p : α}
    {pol : Polarity}
    (hII : ∀ U : Sequent α k, U.PolFree pol.dual p →
      (∃ d : SequentDeriv G (S.comp U), R d) → SequentProves G (U.comp ⟨0, {Form.bot}⟩)) :
    IsSeqULIPRuleFor G R S p pol Form.bot := by
  rw [isSeqULIPRuleFor_iff]
  refine ⟨Form.polFree_bot pol p, fun d a ha ↦ False.elim (by simp at ha), ?_, hII⟩
  rw [comp_singleton_left]
  exact SequentProves.botL S.antecedent S.succedent

private lemma ruleCN_mulip_aux {α : Type u} {G : SequentSystem .conditional}
    {S U : Sequent α .conditional} (hNot : ¬ SequentProves G S)
    {φ₀ ψ₀ : Form α .conditional} (hEq : S.comp U = ⟨0, {φ₀.cond ψ₀}⟩)
    (hProv : SequentProves G (S.comp U)) (F : Form α .conditional) :
    SequentProves G (U.comp ⟨0, {F}⟩) := by
  have hAnt : S.antecedent + U.antecedent = 0 := by
    simpa [Sequent.comp_antecedent] using congrArg Sequent.antecedent hEq
  have hSuc : S.succedent + U.succedent = {φ₀.cond ψ₀} := by
    simpa [Sequent.comp_succedent] using congrArg Sequent.succedent hEq
  have hcard : S.antecedent.card + U.antecedent.card = 0 := by
    simpa [Multiset.card_add] using congrArg Multiset.card hAnt
  have hSA : S.antecedent = 0 := Multiset.card_eq_zero.mp (by omega)
  have hUA : U.antecedent = 0 := Multiset.card_eq_zero.mp (by omega)
  rcases multiset_add_eq_singleton hSuc with ⟨hSS, hUS⟩ | ⟨hSS, hUS⟩
  · exfalso; apply hNot
    have hSU : S = S.comp U := Sequent.ext (by simp [hSA, hUA]) (by simp [hSS, hUS])
    rwa [hSU]
  · have hUU : U = S.comp U := Sequent.ext (by simp [hSA, hUA]) (by simp [hSS, hUS])
    have hU : SequentProves G U := hUU ▸ hProv
    exact SequentProves.weaken hU ⟨0, {F}⟩

private lemma cond_left_pol_ok {α : Type u} {G : SequentSystem .conditional}
    {φ₁ ψ₁ : Form α .conditional} {p : α} {pol : Polarity}
    (hLower : LowerSeqULIP G ⟨{φ₁.cond ψ₁}, 0⟩ p pol)
    (hT'w : (Sequent.mk 0 {φ₁}).weight < (Sequent.mk {φ₁.cond ψ₁} 0).weight)
    (hS'w : (Sequent.mk {ψ₁} 0).weight < (Sequent.mk {φ₁.cond ψ₁} 0).weight) :
    ((ap hLower ⟨0, {φ₁}⟩ hT'w).cond (ap hLower ⟨{ψ₁}, 0⟩ hS'w).neg).neg.PolFree pol p ∧
    ∀ d : Polarity,
      ((ap hLower ⟨0, {φ₁}⟩ hT'w).cond (ap hLower ⟨{ψ₁}, 0⟩ hS'w).neg).neg.polVars d ⊆
      (Sequent.mk {φ₁.cond ψ₁} 0).polVars d := by
  refine ⟨?_, fun d a ha ↦ ?_⟩
  · simpa [Form.polFree_neg_iff, Form.polFree_cond_iff, Polarity.dual_dual] using
      ⟨ap_polFree hLower ⟨0, {φ₁}⟩ hT'w, ap_polFree hLower ⟨{ψ₁}, 0⟩ hS'w⟩
  · simp only [Form.polVars_neg_form, Form.polVars_cond, Polarity.dual_dual,
      Set.mem_union] at ha
    rw [Sequent.mem_polVars_iff]
    left; refine ⟨φ₁.cond ψ₁, Multiset.mem_singleton_self _, ?_⟩
    rw [Form.polVars_cond, Polarity.dual_dual, Set.mem_union]
    rcases ha with ha | ha
    · left
      simpa [polVars_singleton_right] using ap_polVars_subset hLower ⟨0, {φ₁}⟩ hT'w d ha
    · right
      simpa [polVars_singleton_left] using ap_polVars_subset hLower ⟨{ψ₁}, 0⟩ hS'w d ha

private lemma cond_right_pol_ok {α : Type u} {G : SequentSystem .conditional}
    {φ₀ ψ₀ : Form α .conditional} {p : α} {pol : Polarity}
    (hLower : LowerSeqULIP G ⟨0, {φ₀.cond ψ₀}⟩ p pol)
    (hT''w : (Sequent.mk {φ₀} 0).weight < (Sequent.mk 0 {φ₀.cond ψ₀}).weight)
    (hS''w : (Sequent.mk 0 {ψ₀}).weight < (Sequent.mk 0 {φ₀.cond ψ₀}).weight) :
    ((ap hLower ⟨{φ₀}, 0⟩ hT''w).neg.cond (ap hLower ⟨0, {ψ₀}⟩ hS''w)).PolFree pol p ∧
    ∀ d : Polarity,
      ((ap hLower ⟨{φ₀}, 0⟩ hT''w).neg.cond (ap hLower ⟨0, {ψ₀}⟩ hS''w)).polVars d ⊆
      (Sequent.mk 0 {φ₀.cond ψ₀}).polVars d := by
  refine ⟨?_, fun d a ha ↦ ?_⟩
  · simpa [Form.polFree_cond_iff, Form.polFree_neg_iff, Polarity.dual_dual] using
      ⟨ap_polFree hLower ⟨{φ₀}, 0⟩ hT''w, ap_polFree hLower ⟨0, {ψ₀}⟩ hS''w⟩
  · simp only [Form.polVars_cond, Form.polVars_neg_form, Polarity.dual_dual,
      Set.mem_union] at ha
    rw [Sequent.mem_polVars_iff]
    right; refine ⟨φ₀.cond ψ₀, Multiset.mem_singleton_self _, ?_⟩
    rw [Form.polVars_cond, Set.mem_union]
    rcases ha with ha | ha
    · left
      simpa [polVars_singleton_left] using ap_polVars_subset hLower ⟨{φ₀}, 0⟩ hT''w d ha
    · right
      simpa [polVars_singleton_right] using ap_polVars_subset hLower ⟨0, {ψ₀}⟩ hS''w d ha

private lemma cond_left_fst_guard {α : Type u} {G : SequentSystem .conditional}
    {S : Sequent α .conditional} {p : α} {pol : Polarity}
    (hLower : LowerSeqULIP G S p pol) {φ₁ ψ₁ : Form α .conditional}
    (hSeq : S = ⟨{φ₁.cond ψ₁}, 0⟩) (hT' : (Sequent.mk 0 {φ₁}).weight < S.weight)
    {φ₀ ψ₀ : Form α .conditional} (hU : (Sequent.mk 0 {φ₀.cond ψ₀}).PolFree pol.dual p)
    (hφ₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (hφ₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩) :
    SequentProves G ⟨{ap hLower ⟨0, {φ₁}⟩ hT'}, {φ₁}⟩ ∧
      SequentProves G ⟨{φ₁}, {ap hLower ⟨0, {φ₁}⟩ hT'}⟩ := by
  subst hSeq
  rw [Sequent.polFree_singleton_right, Form.polFree_cond_iff, Polarity.dual_dual] at hU
  exact ⟨ap_singleton_right_proves hLower hT',
    SequentProves.cut_singleton hφ₂ (ap_singleton_right_adjoint hLower hT' hU.1 hφ₁)⟩

private lemma cond_right_fst_guard {α : Type u} {G : SequentSystem .conditional}
    {S : Sequent α .conditional} {p : α} {pol : Polarity}
    (hLower : LowerSeqULIP G S p pol) {φ₀ ψ₀ : Form α .conditional}
    (hSeq : S = ⟨0, {φ₀.cond ψ₀}⟩) (hT'' : (Sequent.mk {φ₀} 0).weight < S.weight)
    {φ₁ ψ₁ : Form α .conditional} (hU : (Sequent.mk {φ₁.cond ψ₁} 0).PolFree pol.dual p)
    (hφ₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (hφ₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩) :
    SequentProves G ⟨{(ap hLower ⟨{φ₀}, 0⟩ hT'').neg}, {φ₀}⟩ ∧
      SequentProves G ⟨{φ₀}, {(ap hLower ⟨{φ₀}, 0⟩ hT'').neg}⟩ := by
  subst hSeq
  rw [Sequent.polFree_singleton_left, Polarity.dual_dual, Form.polFree_cond_iff] at hU
  exact ⟨SequentProves.cut_singleton (ap_singleton_left_adjoint_neg hLower hT'' hU.1 hφ₁) hφ₂,
    ap_singleton_left_proves_neg hLower hT''⟩

end SharedHelpers

/-! ### Conditional Logics `CE` and `CEN` (Section 4.1.4) -/

section CEAndCEN

private lemma mulip_last_is_CE_or_CN {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCE ∨ G = .GCEN) {Sq : Sequent α .conditional}
    (d : SequentDeriv G Sq) (hd : d.isModalOrCondLast = true) :
    (∃ φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional,
      Sq = ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩ ∧
      SequentProves G ⟨{φ₀}, {φ₁}⟩ ∧ SequentProves G ⟨{φ₁}, {φ₀}⟩ ∧
      SequentProves G ⟨{ψ₀}, {ψ₁}⟩ ∧ SequentProves G ⟨{ψ₁}, {ψ₀}⟩) ∨
    (∃ φ₀ ψ₀ : Form α .conditional, Sq = ⟨0, {φ₀.cond ψ₀}⟩) := by
  rw [SequentDeriv.isModalOrCondLast_def, SequentDeriv.isAxiomLast_def,
    SequentDeriv.isG3WRuleLast_def] at hd
  cases d with
  | ruleCE _ φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ d₄ =>
    exact Or.inl ⟨φ₀, φ₁, ψ₀, ψ₁, rfl, ⟨d₁⟩, ⟨d₂⟩, ⟨d₃⟩, ⟨d₄⟩⟩
  | ruleCN _ φ₀ ψ₀ _ => exact Or.inr ⟨φ₀, ψ₀, rfl⟩
  | ruleCM h _ _ _ _ _ _ _ | ruleCMC h _ _ _ _ _ _ _ | ruleCKID h _ _ _ _ _ _
  | ruleCKCEM h _ _ _ _ _ _ _ _ _ | ruleCKCEMID h _ _ _ _ _ _ _ _ _ =>
    rcases hG with rfl | rfl <;> exact absurd h (by decide)
  | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR => simp at hd

private lemma ce_comp_cases {α : Type u} {G : SequentSystem .conditional}
    {S U : Sequent α .conditional} (hNot : ¬ SequentProves G S)
    {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional}
    (hEq : S.comp U = ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩) (hProv : SequentProves G (S.comp U)) :
    SequentProves G U ∨
    (S = ⟨{φ₁.cond ψ₁}, 0⟩ ∧ U = ⟨0, {φ₀.cond ψ₀}⟩) ∨
    (S = ⟨0, {φ₀.cond ψ₀}⟩ ∧ U = ⟨{φ₁.cond ψ₁}, 0⟩) := by
  have hAnt : S.antecedent + U.antecedent = {φ₁.cond ψ₁} := by
    simpa [Sequent.comp_antecedent] using congrArg Sequent.antecedent hEq
  have hSuc : S.succedent + U.succedent = {φ₀.cond ψ₀} := by
    simpa [Sequent.comp_succedent] using congrArg Sequent.succedent hEq
  rcases multiset_add_eq_singleton hAnt with ⟨hSA, hUA⟩ | ⟨hSA, hUA⟩ <;>
    rcases multiset_add_eq_singleton hSuc with ⟨hSS, hUS⟩ | ⟨hSS, hUS⟩
  · exfalso; apply hNot
    have hSU : S = S.comp U := Sequent.ext (by simp [hSA, hUA]) (by simp [hSS, hUS])
    rwa [hSU]
  · exact Or.inr (Or.inl ⟨Sequent.ext hSA hSS, Sequent.ext hUA hUS⟩)
  · exact Or.inr (Or.inr ⟨Sequent.ext hSA hSS, Sequent.ext hUA hUS⟩)
  · left
    have hUU : U = S.comp U := Sequent.ext (by simp [hSA, hUA]) (by simp [hSS, hUS])
    rwa [hUU]

private lemma cond_singleton_left_weights {α : Type u} (φ₁ ψ₁ : Form α .conditional) :
    (Sequent.mk 0 {φ₁}).weight < (Sequent.mk {φ₁.cond ψ₁} 0).weight ∧
    (Sequent.mk {ψ₁} 0).weight < (Sequent.mk {φ₁.cond ψ₁} 0).weight := by
  have h1 := Form.one_le_weight φ₁
  have h2 := Form.one_le_weight ψ₁
  simp only [Sequent.weight_mk, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
    Multiset.sum_singleton, Form.weight_cond]
  omega

private lemma cond_singleton_right_weights {α : Type u} (φ₀ ψ₀ : Form α .conditional) :
    (Sequent.mk {φ₀} 0).weight < (Sequent.mk 0 {φ₀.cond ψ₀}).weight ∧
    (Sequent.mk 0 {ψ₀}).weight < (Sequent.mk 0 {φ₀.cond ψ₀}).weight := by
  have h1 := Form.one_le_weight φ₀
  have h2 := Form.one_le_weight ψ₀
  simp only [Sequent.weight_mk, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
    Multiset.sum_singleton, Form.weight_cond]
  omega

private lemma ce_left_derives_guard {α : Type u} {G : SequentSystem .conditional}
    {S : Sequent α .conditional} {p : α} {pol : Polarity}
    (hLower : LowerSeqULIP G S p pol) {φ₁ ψ₁ : Form α .conditional}
    (hSeq : S = ⟨{φ₁.cond ψ₁}, 0⟩)
    (hT' : (Sequent.mk 0 {φ₁}).weight < S.weight)
    (hS' : (Sequent.mk {ψ₁} 0).weight < S.weight)
    {φ₀ ψ₀ : Form α .conditional} (hU : (Sequent.mk 0 {φ₀.cond ψ₀}).PolFree pol.dual p)
    (hφ₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (hφ₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩)
    (hψ₁ : SequentProves G ⟨{ψ₀}, {ψ₁}⟩) (hψ₂ : SequentProves G ⟨{ψ₁}, {ψ₀}⟩) :
    (SequentProves G ⟨{ap hLower ⟨0, {φ₁}⟩ hT'}, {φ₁}⟩ ∧
      SequentProves G ⟨{φ₁}, {ap hLower ⟨0, {φ₁}⟩ hT'}⟩) ∧
    (SequentProves G ⟨{(ap hLower ⟨{ψ₁}, 0⟩ hS').neg}, {ψ₁}⟩ ∧
      SequentProves G ⟨{ψ₁}, {(ap hLower ⟨{ψ₁}, 0⟩ hS').neg}⟩) := by
  subst hSeq
  have hFst := cond_left_fst_guard hLower rfl hT' hU hφ₁ hφ₂
  rw [Sequent.polFree_singleton_right, Form.polFree_cond_iff, Polarity.dual_dual] at hU
  exact ⟨hFst,
    ⟨SequentProves.cut_singleton (ap_singleton_left_adjoint_neg hLower hS' hU.2 hψ₂) hψ₁,
      ap_singleton_left_proves_neg hLower hS'⟩⟩

private lemma ce_right_derives_guard {α : Type u} {G : SequentSystem .conditional}
    {S : Sequent α .conditional} {p : α} {pol : Polarity}
    (hLower : LowerSeqULIP G S p pol) {φ₀ ψ₀ : Form α .conditional}
    (hSeq : S = ⟨0, {φ₀.cond ψ₀}⟩)
    (hT'' : (Sequent.mk {φ₀} 0).weight < S.weight)
    (hS'' : (Sequent.mk 0 {ψ₀}).weight < S.weight)
    {φ₁ ψ₁ : Form α .conditional} (hU : (Sequent.mk {φ₁.cond ψ₁} 0).PolFree pol.dual p)
    (hφ₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (hφ₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩)
    (hψ₁ : SequentProves G ⟨{ψ₀}, {ψ₁}⟩) (hψ₂ : SequentProves G ⟨{ψ₁}, {ψ₀}⟩) :
    (SequentProves G ⟨{(ap hLower ⟨{φ₀}, 0⟩ hT'').neg}, {φ₀}⟩ ∧
      SequentProves G ⟨{φ₀}, {(ap hLower ⟨{φ₀}, 0⟩ hT'').neg}⟩) ∧
    (SequentProves G ⟨{ap hLower ⟨0, {ψ₀}⟩ hS''}, {ψ₀}⟩ ∧
      SequentProves G ⟨{ψ₀}, {ap hLower ⟨0, {ψ₀}⟩ hS''}⟩) := by
  subst hSeq
  have hFst := cond_right_fst_guard hLower rfl hT'' hU hφ₁ hφ₂
  rw [Sequent.polFree_singleton_left, Polarity.dual_dual, Form.polFree_cond_iff] at hU
  exact ⟨hFst,
    ⟨ap_singleton_right_proves hLower hS'',
      SequentProves.cut_singleton hψ₁ (ap_singleton_right_adjoint hLower hS'' hU.2 hψ₂)⟩⟩

private lemma hasMULIP_GCE_or_GCEN {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCE ∨ G = .GCEN) : HasMULIP (α := α) G := by
  have hCE : G.hasRuleCE = true := by rcases hG with rfl | rfl <;> rfl
  rw [hasMULIP_iff]
  intro S p pol
  by_cases hLower : LowerSeqULIP G S p pol
  swap
  · exact ⟨Form.bot, fun h ↦ absurd h hLower⟩
  by_cases hProv : SequentProves G S
  · exact ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_top_of_proves hProv⟩
  by_cases hLeft : ∃ φ₁ ψ₁ : Form α .conditional, S = ⟨{φ₁.cond ψ₁}, 0⟩
  · rcases hLeft with ⟨φ₁, ψ₁, rfl⟩
    obtain ⟨hT'w, hS'w⟩ := cond_singleton_left_weights φ₁ ψ₁
    let aT' := ap hLower ⟨0, {φ₁}⟩ hT'w
    let aS' := ap hLower ⟨{ψ₁}, 0⟩ hS'w
    by_cases hGuard :
        (SequentProves G ⟨{aT'}, {φ₁}⟩ ∧ SequentProves G ⟨{φ₁}, {aT'}⟩) ∧
        (SequentProves G ⟨{aS'.neg}, {ψ₁}⟩ ∧ SequentProves G ⟨{ψ₁}, {aS'.neg}⟩)
    · refine ⟨(aT'.cond aS'.neg).neg, fun _ ↦ ?_⟩
      obtain ⟨hPol, hVars⟩ := cond_left_pol_ok hLower hT'w hS'w
      rw [isSeqULIPRuleFor_iff]
      refine ⟨hPol, hVars, ?_, ?_⟩
      · rw [comp_singleton_left]
        exact SequentProves.neg_left
          (SequentProves.ruleCE hCE hGuard.1.1 hGuard.1.2 hGuard.2.1 hGuard.2.2)
      · intro U hU ⟨d, hd⟩
        rcases mulip_last_is_CE_or_CN hG d hd with
          ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, hψ₁, hψ₂⟩ | ⟨φ₀', ψ₀', hEq⟩
        · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', rfl⟩ | ⟨hS', _⟩
          · exact SequentProves.weaken hUprov ⟨0, {(aT'.cond aS'.neg).neg}⟩
          · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').1)
            have hce := SequentProves.ruleCE hCE
              (SequentProves.cut_singleton hφ₁ hGuard.1.2)
              (SequentProves.cut_singleton hGuard.1.1 hφ₂)
              (SequentProves.cut_singleton hψ₁ hGuard.2.2)
              (SequentProves.cut_singleton hGuard.2.1 hψ₂)
            rw [comp_singleton_right]
            exact SequentProves.neg_right hce
          · exact absurd (Sequent.mk.inj hS').1 (Multiset.singleton_ne_zero _)
        · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
    · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U hU ⟨d, hd⟩ ↦ ?_⟩
      rcases mulip_last_is_CE_or_CN hG d hd with
        ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, hψ₁, hψ₂⟩ | ⟨φ₀', ψ₀', hEq⟩
      · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', rfl⟩ | ⟨hS', _⟩
        · exact SequentProves.weaken hUprov ⟨0, {Form.bot}⟩
        · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').1)
          exact absurd (ce_left_derives_guard hLower rfl hT'w hS'w hU hφ₁ hφ₂ hψ₁ hψ₂) hGuard
        · exact absurd (Sequent.mk.inj hS').1 (Multiset.singleton_ne_zero _)
      · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
  by_cases hRight : ∃ φ₀ ψ₀ : Form α .conditional, S = ⟨0, {φ₀.cond ψ₀}⟩
  · rcases hRight with ⟨φ₀, ψ₀, rfl⟩
    obtain ⟨hT''w, hS''w⟩ := cond_singleton_right_weights φ₀ ψ₀
    let aT'' := ap hLower ⟨{φ₀}, 0⟩ hT''w
    let aS'' := ap hLower ⟨0, {ψ₀}⟩ hS''w
    by_cases hGuard :
        (SequentProves G ⟨{aT''.neg}, {φ₀}⟩ ∧ SequentProves G ⟨{φ₀}, {aT''.neg}⟩) ∧
        (SequentProves G ⟨{aS''}, {ψ₀}⟩ ∧ SequentProves G ⟨{ψ₀}, {aS''}⟩)
    · refine ⟨aT''.neg.cond aS'', fun _ ↦ ?_⟩
      obtain ⟨hPol, hVars⟩ := cond_right_pol_ok hLower hT''w hS''w
      rw [isSeqULIPRuleFor_iff]
      refine ⟨hPol, hVars, ?_, ?_⟩
      · simpa [Sequent.comp_def] using
          SequentProves.ruleCE hCE hGuard.1.2 hGuard.1.1 hGuard.2.2 hGuard.2.1
      · intro U hU ⟨d, hd⟩
        rcases mulip_last_is_CE_or_CN hG d hd with
          ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, hψ₁, hψ₂⟩ | ⟨φ₀', ψ₀', hEq⟩
        · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', _⟩ | ⟨hS', rfl⟩
          · exact SequentProves.weaken hUprov ⟨0, {aT''.neg.cond aS''}⟩
          · exact absurd (Sequent.mk.inj hS').2 (Multiset.singleton_ne_zero _)
          · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').2)
            simpa [Sequent.comp_def] using SequentProves.ruleCE hCE
              (SequentProves.cut_singleton hGuard.1.1 hφ₁)
              (SequentProves.cut_singleton hφ₂ hGuard.1.2)
              (SequentProves.cut_singleton hGuard.2.1 hψ₁)
              (SequentProves.cut_singleton hψ₂ hGuard.2.2)
        · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
    · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U hU ⟨d, hd⟩ ↦ ?_⟩
      rcases mulip_last_is_CE_or_CN hG d hd with
        ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, hψ₁, hψ₂⟩ | ⟨φ₀', ψ₀', hEq⟩
      · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', _⟩ | ⟨hS', rfl⟩
        · exact SequentProves.weaken hUprov ⟨0, {Form.bot}⟩
        · exact absurd (Sequent.mk.inj hS').2 (Multiset.singleton_ne_zero _)
        · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').2)
          exact absurd (ce_right_derives_guard hLower rfl hT''w hS''w hU hφ₁ hφ₂ hψ₁ hψ₂) hGuard
      · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
  · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U _ ⟨d, hd⟩ ↦ ?_⟩
    rcases mulip_last_is_CE_or_CN hG d hd with
      ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, _, _, _, _⟩ | ⟨φ₀', ψ₀', hEq⟩
    · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', _⟩ | ⟨hS', _⟩
      · exact SequentProves.weaken hUprov ⟨0, {Form.bot}⟩
      · exact absurd ⟨φ₁', ψ₁', hS'⟩ hLeft
      · exact absurd ⟨φ₀', ψ₀', hS'⟩ hRight
    · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _

/-- `GCE` has the modal uniform Lyndon interpolation property (Section 4.1.4). -/
theorem hasMULIP_GCE {α : Type u} : HasMULIP (α := α) .GCE := hasMULIP_GCE_or_GCEN (Or.inl rfl)

/-- `GCEN` has the modal uniform Lyndon interpolation property (Section 4.1.4). -/
theorem hasMULIP_GCEN {α : Type u} : HasMULIP (α := α) .GCEN := hasMULIP_GCE_or_GCEN (Or.inr rfl)

end CEAndCEN

/-! ### Conditional Logics `CM` and `CMN` (Section 4.1.5) -/

section CMAndCMN

private lemma mulip_last_is_CM_or_CN {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCM ∨ G = .GCMN) {Sq : Sequent α .conditional}
    (d : SequentDeriv G Sq) (hd : d.isModalOrCondLast = true) :
    (∃ φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional,
      Sq = ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩ ∧
      SequentProves G ⟨{φ₀}, {φ₁}⟩ ∧ SequentProves G ⟨{φ₁}, {φ₀}⟩ ∧
      SequentProves G ⟨{ψ₁}, {ψ₀}⟩) ∨
    (∃ φ₀ ψ₀ : Form α .conditional, Sq = ⟨0, {φ₀.cond ψ₀}⟩) := by
  rw [SequentDeriv.isModalOrCondLast_def, SequentDeriv.isAxiomLast_def,
    SequentDeriv.isG3WRuleLast_def] at hd
  cases d with
  | ruleCM _ φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ =>
    exact Or.inl ⟨φ₀, φ₁, ψ₀, ψ₁, rfl, ⟨d₁⟩, ⟨d₂⟩, ⟨d₃⟩⟩
  | ruleCN _ φ₀ ψ₀ _ => exact Or.inr ⟨φ₀, ψ₀, rfl⟩
  | ruleCE h _ _ _ _ _ _ _ _ | ruleCMC h _ _ _ _ _ _ _ | ruleCKID h _ _ _ _ _ _
  | ruleCKCEM h _ _ _ _ _ _ _ _ _ | ruleCKCEMID h _ _ _ _ _ _ _ _ _ =>
    rcases hG with rfl | rfl <;> exact absurd h (by decide)
  | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR => simp at hd

private lemma hasMULIP_GCM_or_GCMN {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCM ∨ G = .GCMN) : HasMULIP (α := α) G := by
  have hCM : G.hasRuleCM = true := by rcases hG with rfl | rfl <;> rfl
  rw [hasMULIP_iff]
  intro S p pol
  by_cases hLower : LowerSeqULIP G S p pol
  swap
  · exact ⟨Form.bot, fun h ↦ absurd h hLower⟩
  by_cases hProv : SequentProves G S
  · exact ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_top_of_proves hProv⟩
  by_cases hLeft : ∃ φ₁ ψ₁ : Form α .conditional, S = ⟨{φ₁.cond ψ₁}, 0⟩
  · rcases hLeft with ⟨φ₁, ψ₁, rfl⟩
    obtain ⟨hT'w, hS'w⟩ := cond_singleton_left_weights φ₁ ψ₁
    let aT' := ap hLower ⟨0, {φ₁}⟩ hT'w
    let aS' := ap hLower ⟨{ψ₁}, 0⟩ hS'w
    by_cases hGuard : SequentProves G ⟨{aT'}, {φ₁}⟩ ∧ SequentProves G ⟨{φ₁}, {aT'}⟩
    · refine ⟨(aT'.cond aS'.neg).neg, fun _ ↦ ?_⟩
      obtain ⟨hPol, hVars⟩ := cond_left_pol_ok hLower hT'w hS'w
      rw [isSeqULIPRuleFor_iff]
      refine ⟨hPol, hVars, ?_, ?_⟩
      · rw [comp_singleton_left]
        exact SequentProves.neg_left
          (SequentProves.ruleCM hCM hGuard.1 hGuard.2 (ap_singleton_left_proves_neg hLower hS'w))
      · intro U hU ⟨d, hd⟩
        rcases mulip_last_is_CM_or_CN hG d hd with
          ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, hψ⟩ | ⟨φ₀', ψ₀', hEq⟩
        · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', rfl⟩ | ⟨hS', _⟩
          · exact SequentProves.weaken hUprov ⟨0, {(aT'.cond aS'.neg).neg}⟩
          · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').1)
            rw [Sequent.polFree_singleton_right, Form.polFree_cond_iff, Polarity.dual_dual] at hU
            have hcm := SequentProves.ruleCM hCM
              (SequentProves.cut_singleton hφ₁ hGuard.2)
              (SequentProves.cut_singleton hGuard.1 hφ₂)
              (ap_singleton_left_adjoint_neg hLower hS'w hU.2 hψ)
            rw [comp_singleton_right]
            exact SequentProves.neg_right hcm
          · exact absurd (Sequent.mk.inj hS').1 (Multiset.singleton_ne_zero _)
        · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
    · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U hU ⟨d, hd⟩ ↦ ?_⟩
      rcases mulip_last_is_CM_or_CN hG d hd with
        ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, _⟩ | ⟨φ₀', ψ₀', hEq⟩
      · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', rfl⟩ | ⟨hS', _⟩
        · exact SequentProves.weaken hUprov ⟨0, {Form.bot}⟩
        · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').1)
          exact absurd (cond_left_fst_guard hLower rfl hT'w hU hφ₁ hφ₂) hGuard
        · exact absurd (Sequent.mk.inj hS').1 (Multiset.singleton_ne_zero _)
      · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
  by_cases hRight : ∃ φ₀ ψ₀ : Form α .conditional, S = ⟨0, {φ₀.cond ψ₀}⟩
  · rcases hRight with ⟨φ₀, ψ₀, rfl⟩
    obtain ⟨hT''w, hS''w⟩ := cond_singleton_right_weights φ₀ ψ₀
    let aT'' := ap hLower ⟨{φ₀}, 0⟩ hT''w
    let aS'' := ap hLower ⟨0, {ψ₀}⟩ hS''w
    by_cases hGuard : SequentProves G ⟨{aT''.neg}, {φ₀}⟩ ∧ SequentProves G ⟨{φ₀}, {aT''.neg}⟩
    · refine ⟨aT''.neg.cond aS'', fun _ ↦ ?_⟩
      obtain ⟨hPol, hVars⟩ := cond_right_pol_ok hLower hT''w hS''w
      rw [isSeqULIPRuleFor_iff]
      refine ⟨hPol, hVars, ?_, ?_⟩
      · simpa [Sequent.comp_def] using
          SequentProves.ruleCM hCM hGuard.2 hGuard.1 (ap_singleton_right_proves hLower hS''w)
      · intro U hU ⟨d, hd⟩
        rcases mulip_last_is_CM_or_CN hG d hd with
          ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, hψ⟩ | ⟨φ₀', ψ₀', hEq⟩
        · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', _⟩ | ⟨hS', rfl⟩
          · exact SequentProves.weaken hUprov ⟨0, {aT''.neg.cond aS''}⟩
          · exact absurd (Sequent.mk.inj hS').2 (Multiset.singleton_ne_zero _)
          · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').2)
            rw [Sequent.polFree_singleton_left, Polarity.dual_dual, Form.polFree_cond_iff] at hU
            simpa [Sequent.comp_def] using SequentProves.ruleCM hCM
              (SequentProves.cut_singleton hGuard.1 hφ₁)
              (SequentProves.cut_singleton hφ₂ hGuard.2)
              (ap_singleton_right_adjoint hLower hS''w hU.2 hψ)
        · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
    · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U hU ⟨d, hd⟩ ↦ ?_⟩
      rcases mulip_last_is_CM_or_CN hG d hd with
        ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, hφ₁, hφ₂, _⟩ | ⟨φ₀', ψ₀', hEq⟩
      · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', _⟩ | ⟨hS', rfl⟩
        · exact SequentProves.weaken hUprov ⟨0, {Form.bot}⟩
        · exact absurd (Sequent.mk.inj hS').2 (Multiset.singleton_ne_zero _)
        · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp (Sequent.mk.inj hS').2)
          exact absurd (cond_right_fst_guard hLower rfl hT''w hU hφ₁ hφ₂) hGuard
      · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
  · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U _ ⟨d, hd⟩ ↦ ?_⟩
    rcases mulip_last_is_CM_or_CN hG d hd with
      ⟨φ₀', φ₁', ψ₀', ψ₁', hEq, _, _, _⟩ | ⟨φ₀', ψ₀', hEq⟩
    · rcases ce_comp_cases hProv hEq ⟨d⟩ with hUprov | ⟨hS', _⟩ | ⟨hS', _⟩
      · exact SequentProves.weaken hUprov ⟨0, {Form.bot}⟩
      · exact absurd ⟨φ₁', ψ₁', hS'⟩ hLeft
      · exact absurd ⟨φ₀', ψ₀', hS'⟩ hRight
    · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _

/-- `GCM` has the modal uniform Lyndon interpolation property (Section 4.1.5). -/
theorem hasMULIP_GCM {α : Type u} : HasMULIP (α := α) .GCM := hasMULIP_GCM_or_GCMN (Or.inl rfl)

/-- `GCMN` has the modal uniform Lyndon interpolation property (Section 4.1.5). -/
theorem hasMULIP_GCMN {α : Type u} : HasMULIP (α := α) .GCMN := hasMULIP_GCM_or_GCMN (Or.inr rfl)

end CMAndCMN

/-! ### Conditional Logics `CMC` and `CK` (Section 4.1.6) -/

section CMCAndCK

private def condFst {α : Type u} : Form α .conditional → Form α .conditional
  | .cond φ _ => φ
  | φ => φ

private def condSnd {α : Type u} : Form α .conditional → Form α .conditional
  | .cond _ ψ => ψ
  | ψ => ψ

@[simp] private lemma condFst_cond {α : Type u} (φ ψ : Form α .conditional) :
    condFst (φ.cond ψ) = φ := rfl

@[simp] private lemma condSnd_cond {α : Type u} (φ ψ : Form α .conditional) :
    condSnd (φ.cond ψ) = ψ := rfl

private lemma multiset_add_eq_map {β : Type u} {γ : Type u} (f : β → γ)
    {A B : Multiset γ} {P : Multiset β} (h : A + B = P.map f) :
    ∃ P₁ P₂ : Multiset β, P = P₁ + P₂ ∧ A = P₁.map f ∧ B = P₂.map f := by
  classical
  induction A using Multiset.induction generalizing P with
  | empty => exact ⟨0, P, by simp, rfl, by simpa using h⟩
  | cons a A' ih =>
    have ha : a ∈ P.map f := h ▸ (Multiset.cons_add a A' B ▸ Multiset.mem_cons_self a (A' + B))
    rw [Multiset.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.cons_add, Multiset.map_cons] at h
    obtain ⟨P₁, P₂, hP', hA', hB⟩ := ih ((Multiset.cons_inj_right (f x)).mp h)
    refine ⟨x ::ₘ P₁, P₂, ?_, by simp [hA'], hB⟩
    rw [hP', Multiset.cons_add]

private lemma ruleCMC_multiset {α : Type u} {G : SequentSystem .conditional}
    (hG : G.hasRuleCMC = true) {Γ : Multiset (Form α .conditional)}
    (hne : Γ ≠ 0) (hCond : ∀ ξ ∈ Γ, ∃ a b : Form α .conditional, ξ = a.cond b)
    {φ₀ ψ₀ : Form α .conditional}
    (h₁ : ∀ ξ ∈ Γ, SequentProves G ⟨{φ₀}, {condFst ξ}⟩)
    (h₂ : ∀ ξ ∈ Γ, SequentProves G ⟨{condFst ξ}, {φ₀}⟩)
    (h₃ : SequentProves G ⟨Γ.map condSnd, {ψ₀}⟩) :
    SequentProves G ⟨Γ, {φ₀.cond ψ₀}⟩ := by
  let l : List (Form α .conditional × Form α .conditional) :=
    Γ.toList.map fun ξ ↦ (condFst ξ, condSnd ξ)
  have hl_ne : l ≠ [] := by
    intro hnil
    rw [List.map_eq_nil_iff, Multiset.toList_eq_nil] at hnil
    exact hne hnil
  have hmem_l : ∀ p ∈ l, ∃ ξ ∈ Γ, p = (condFst ξ, condSnd ξ) := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, Multiset.mem_toList.mp hξ, rfl⟩
  have hMapCond : Multiset.ofList (l.map fun p ↦ p.1.cond p.2) = Γ := by
    have h1 : Multiset.ofList (l.map fun p ↦ p.1.cond p.2) =
        Γ.map (fun ξ ↦ (condFst ξ).cond (condSnd ξ)) := by
      change Multiset.ofList
        ((Γ.toList.map fun ξ ↦ (condFst ξ, condSnd ξ)).map fun p ↦ p.1.cond p.2) = _
      rw [List.map_map]
      change Multiset.map (fun ξ ↦ (condFst ξ).cond (condSnd ξ)) (Multiset.ofList Γ.toList) = _
      rw [Multiset.coe_toList]
    rw [h1]
    conv_rhs => rw [← Multiset.map_id Γ]
    exact Multiset.map_congr rfl fun ξ hξ ↦ by
      obtain ⟨a, b, rfl⟩ := hCond ξ hξ; rfl
  have hMapSnd : Multiset.ofList (l.map Prod.snd) = Γ.map condSnd := by
    change Multiset.ofList ((Γ.toList.map fun ξ ↦ (condFst ξ, condSnd ξ)).map Prod.snd) = _
    rw [List.map_map]
    change Multiset.map condSnd (Multiset.ofList Γ.toList) = _
    rw [Multiset.coe_toList]
  rw [← hMapCond]
  refine SequentProves.ruleCMC hG l hl_ne (fun p hp ↦ ?_) (fun p hp ↦ ?_) (hMapSnd.symm ▸ h₃)
  · obtain ⟨ξ, hξ, rfl⟩ := hmem_l p hp; exact h₁ ξ hξ
  · obtain ⟨ξ, hξ, rfl⟩ := hmem_l p hp; exact h₂ ξ hξ

private lemma weight_map_condSnd_le {α : Type u} {Γ : Multiset (Form α .conditional)}
    (hCond : ∀ ξ ∈ Γ, ∃ a b : Form α .conditional, ξ = a.cond b) :
    ((Γ.map condSnd).map Form.weight).sum ≤ (Γ.map Form.weight).sum := by
  induction Γ using Multiset.induction with
  | empty => simp
  | cons ξ s ih =>
    obtain ⟨a, b, rfl⟩ := hCond ξ (Multiset.mem_cons_self _ _)
    have hs := ih fun η hη ↦ hCond η (Multiset.mem_cons_of_mem hη)
    simp only [Multiset.map_cons, Multiset.sum_cons, condSnd_cond, Form.weight_cond] at hs ⊢
    omega

private lemma weight_map_condSnd_lt {α : Type u} {Γ : Multiset (Form α .conditional)}
    (hne : Γ ≠ 0) (hCond : ∀ ξ ∈ Γ, ∃ a b : Form α .conditional, ξ = a.cond b) :
    ((Γ.map condSnd).map Form.weight).sum < (Γ.map Form.weight).sum := by
  obtain ⟨ξ, hξ⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hξ
  obtain ⟨a, b, rfl⟩ := hCond ξ (Multiset.mem_cons_self _ _)
  have hs := weight_map_condSnd_le fun η hη ↦ hCond η (Multiset.mem_cons_of_mem hη)
  have hpos := Form.one_le_weight a
  simp only [Multiset.map_cons, Multiset.sum_cons, condSnd_cond, Form.weight_cond] at hs ⊢
  omega

private lemma polVars_map_condSnd_subset {α : Type u} {Γ : Multiset (Form α .conditional)}
    (hCond : ∀ ξ ∈ Γ, ∃ a b : Form α .conditional, ξ = a.cond b) (d : Polarity) {a : α}
    (ha : ∃ η ∈ Γ.map condSnd, a ∈ η.polVars d.dual) :
    ∃ ξ ∈ Γ, a ∈ ξ.polVars d.dual := by
  rcases ha with ⟨η, hη, haη⟩
  rw [Multiset.mem_map] at hη
  rcases hη with ⟨ξ, hξ, rfl⟩
  obtain ⟨x, y, rfl⟩ := hCond ξ hξ
  refine ⟨x.cond y, hξ, ?_⟩
  rw [Form.polVars_cond]; right; exact haη

private lemma polVars_condFst_subset {α : Type u} {S : Sequent α .conditional}
    (hCond : ∀ ξ ∈ S.antecedent, ∃ a b : Form α .conditional, ξ = a.cond b)
    {ξ : Form α .conditional} (hξ : ξ ∈ S.antecedent) (d : Polarity) :
    (condFst ξ).polVars d ⊆ S.polVars d := by
  intro x hx
  obtain ⟨a, b, rfl⟩ := hCond ξ hξ
  rw [Sequent.mem_polVars_iff]
  left; refine ⟨a.cond b, hξ, ?_⟩
  rw [Form.polVars_cond, Polarity.dual_dual]; left; exact hx

private lemma weight_condFst_lt_of_mem {α : Type u} {S : Sequent α .conditional}
    (hCond : ∀ ξ ∈ S.antecedent, ∃ a b : Form α .conditional, ξ = a.cond b)
    {ξ : Form α .conditional} (hξ : ξ ∈ S.antecedent) :
    (Sequent.mk 0 {condFst ξ}).weight < S.weight := by
  obtain ⟨a, b, rfl⟩ := hCond ξ hξ
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hξ
  have hpos := Form.one_le_weight b
  have hS : S.weight = (a.cond b).weight + (s.map Form.weight).sum +
      (S.succedent.map Form.weight).sum := by
    rw [Sequent.weight_def, hs, Multiset.map_cons, Multiset.sum_cons]
  simp only [Sequent.weight_mk, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
    Multiset.sum_singleton, condFst_cond, zero_add]
  rw [hS, Form.weight_cond]
  omega

private lemma mulip_last_is_CMC_or_CN {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCMC ∨ G = .GCK) {Sq : Sequent α .conditional}
    (d : SequentDeriv G Sq) (hd : d.isModalOrCondLast = true) :
    (∃ (l : List (Form α .conditional × Form α .conditional)) (_ : l ≠ [])
      (φ₀ ψ₀ : Form α .conditional),
      Sq = ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), {φ₀.cond ψ₀}⟩ ∧
      (∀ p ∈ l, SequentProves G ⟨{φ₀}, {p.1}⟩) ∧
      (∀ p ∈ l, SequentProves G ⟨{p.1}, {φ₀}⟩) ∧
      SequentProves G ⟨Multiset.ofList (l.map Prod.snd), {ψ₀}⟩) ∨
    (∃ φ₀ ψ₀ : Form α .conditional, Sq = ⟨0, {φ₀.cond ψ₀}⟩) := by
  rw [SequentDeriv.isModalOrCondLast_def, SequentDeriv.isAxiomLast_def,
    SequentDeriv.isG3WRuleLast_def] at hd
  cases d with
  | ruleCMC _ l hl φ₀ ψ₀ ds₁ ds₂ d₃ =>
    exact Or.inl ⟨l, hl, φ₀, ψ₀, rfl, fun p hp ↦ ⟨ds₁ p hp⟩, fun p hp ↦ ⟨ds₂ p hp⟩, ⟨d₃⟩⟩
  | ruleCN _ φ₀ ψ₀ _ =>
    exact Or.inr ⟨φ₀, ψ₀, rfl⟩
  | ruleCE h _ _ _ _ _ _ _ _ | ruleCM h _ _ _ _ _ _ _ | ruleCKID h _ _ _ _ _ _
  | ruleCKCEM h _ _ _ _ _ _ _ _ _ | ruleCKCEMID h _ _ _ _ _ _ _ _ _ =>
    rcases hG with rfl | rfl <;> exact absurd h (by decide)
  | ax | botL | andL | andR | orL | orR | impL | impR | weakL | weakR => simp at hd

private lemma cmc_split_premise {α : Type u} {G : SequentSystem .conditional}
    {S U : Sequent α .conditional} {l : List (Form α .conditional × Form α .conditional)}
    {φ₀' ψ₀' : Form α .conditional}
    (hEq : S.comp U = ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), {φ₀'.cond ψ₀'}⟩)
    (h₁ : ∀ p ∈ l, SequentProves G ⟨{φ₀'}, {p.1}⟩)
    (h₂ : ∀ p ∈ l, SequentProves G ⟨{p.1}, {φ₀'}⟩)
    (h₃ : SequentProves G ⟨Multiset.ofList (l.map Prod.snd), {ψ₀'}⟩) :
    (∀ ξ ∈ S.antecedent, ∃ a b : Form α .conditional, ξ = a.cond b) ∧
    (∀ ξ ∈ S.antecedent,
      SequentProves G ⟨{φ₀'}, {condFst ξ}⟩ ∧ SequentProves G ⟨{condFst ξ}, {φ₀'}⟩) ∧
    (∀ η ∈ U.antecedent, ∃ a b : Form α .conditional, η = a.cond b) ∧
    (∀ η ∈ U.antecedent,
      SequentProves G ⟨{φ₀'}, {condFst η}⟩ ∧ SequentProves G ⟨{condFst η}, {φ₀'}⟩) ∧
    SequentProves G ⟨S.antecedent.map condSnd + U.antecedent.map condSnd, {ψ₀'}⟩ ∧
    ((S.succedent = {φ₀'.cond ψ₀'} ∧ U.succedent = 0) ∨
      (S.succedent = 0 ∧ U.succedent = {φ₀'.cond ψ₀'})) := by
  have hAnt : S.antecedent + U.antecedent =
      (Multiset.ofList l).map fun p ↦ p.1.cond p.2 := by
    simpa [Sequent.comp_antecedent] using congrArg Sequent.antecedent hEq
  have hSuc : S.succedent + U.succedent = {φ₀'.cond ψ₀'} := by
    simpa [Sequent.comp_succedent] using congrArg Sequent.succedent hEq
  obtain ⟨PS, PU, hP, hSA, hUA⟩ := multiset_add_eq_map
    (fun p : Form α .conditional × Form α .conditional ↦ p.1.cond p.2) hAnt
  have hmemS : ∀ ξ ∈ S.antecedent, ∃ p ∈ l, ξ = p.1.cond p.2 := by
    intro ξ hξ
    rw [hSA, Multiset.mem_map] at hξ
    rcases hξ with ⟨p, hp, rfl⟩
    exact ⟨p, Multiset.mem_coe.mp (hP ▸ Multiset.mem_add.mpr (Or.inl hp)), rfl⟩
  have hmemU : ∀ η ∈ U.antecedent, ∃ p ∈ l, η = p.1.cond p.2 := by
    intro η hη
    rw [hUA, Multiset.mem_map] at hη
    rcases hη with ⟨p, hp, rfl⟩
    exact ⟨p, Multiset.mem_coe.mp (hP ▸ Multiset.mem_add.mpr (Or.inr hp)), rfl⟩
  have hSnd : S.antecedent.map condSnd + U.antecedent.map condSnd =
      Multiset.ofList (l.map Prod.snd) := by
    have hS1 : S.antecedent.map condSnd = PS.map Prod.snd := by
      rw [hSA, Multiset.map_map]
      exact Multiset.map_congr rfl fun p _ ↦ rfl
    have hU1 : U.antecedent.map condSnd = PU.map Prod.snd := by
      rw [hUA, Multiset.map_map]
      exact Multiset.map_congr rfl fun p _ ↦ rfl
    rw [hS1, hU1, ← Multiset.map_add, ← hP]
    rfl
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun η hη ↦ ?_, fun η hη ↦ ?_, hSnd ▸ h₃,
    multiset_add_eq_singleton hSuc⟩
  · obtain ⟨p, _, rfl⟩ := hmemS ξ hξ; exact ⟨p.1, p.2, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hmemS ξ hξ; exact ⟨h₁ p hp, h₂ p hp⟩
  · obtain ⟨p, _, rfl⟩ := hmemU η hη; exact ⟨p.1, p.2, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hmemU η hη; exact ⟨h₁ p hp, h₂ p hp⟩

private lemma cmc_polFree_condSnd {α : Type u} {U : Sequent α .conditional} {pol : Polarity}
    {p : α} (hU : U.PolFree pol.dual p)
    (hCond : ∀ η ∈ U.antecedent, ∃ a b : Form α .conditional, η = a.cond b) :
    (∀ η ∈ U.antecedent, (condFst η).PolFree pol.dual p) ∧
    (∀ y ∈ U.antecedent.map condSnd, y.PolFree pol p) := by
  rw [Sequent.polFree_iff, Polarity.dual_dual] at hU
  refine ⟨fun η hη ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := hCond η hη
    exact ((Form.polFree_cond_iff).mp (hU.1 _ hη)).1
  · rw [Multiset.mem_map] at hy
    rcases hy with ⟨η, hη, rfl⟩
    obtain ⟨a, b, rfl⟩ := hCond η hη
    exact ((Form.polFree_cond_iff).mp (hU.1 _ hη)).2

private lemma polFree_cond_of_mem_succedent {α : Type u} {U : Sequent α .conditional}
    {pol : Polarity} {p : α} {φ₀ ψ₀ : Form α .conditional}
    (hU : U.PolFree pol.dual p) (hMem : U.succedent = {φ₀.cond ψ₀}) :
    φ₀.PolFree pol p ∧ ψ₀.PolFree pol.dual p := by
  have h0 := (Sequent.polFree_iff.mp hU).2 (φ₀.cond ψ₀) (hMem ▸ Multiset.mem_singleton_self _)
  simpa [Form.polFree_cond_iff, Polarity.dual_dual] using h0

private lemma hasMULIP_GCMC_or_GCK {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCMC ∨ G = .GCK) : HasMULIP (α := α) G := by
  have hCMC : G.hasRuleCMC = true := by rcases hG with rfl | rfl <;> rfl
  rw [hasMULIP_iff]
  intro S p pol
  by_cases hLower : LowerSeqULIP G S p pol
  swap
  · exact ⟨Form.bot, fun h ↦ absurd h hLower⟩
  by_cases hProv : SequentProves G S
  · exact ⟨Form.top, fun _ ↦ isSeqULIPRuleFor_top_of_proves hProv⟩
  rcases S with ⟨Γ, Δ⟩
  by_cases hZero : Δ = 0 ∧ Γ ≠ 0 ∧ ∀ ξ ∈ Γ, ∃ a b : Form α .conditional, ξ = a.cond b
  · rcases hZero with ⟨rfl, hne, hCond⟩
    have hS'w : (Sequent.mk (Γ.map condSnd) 0).weight < (Sequent.mk Γ 0).weight := by
      simpa [Sequent.weight_mk] using weight_map_condSnd_lt hne hCond
    let aS' := ap hLower ⟨Γ.map condSnd, 0⟩ hS'w
    by_cases hEx : ∃ χ : Form α .conditional,
        χ.PolFree pol p ∧ (∀ d : Polarity, χ.polVars d ⊆ (Sequent.mk Γ 0).polVars d) ∧
        (∀ ξ ∈ Γ, SequentProves G ⟨{condFst ξ}, {χ}⟩ ∧ SequentProves G ⟨{χ}, {condFst ξ}⟩)
    · obtain ⟨χ, hχFree, hχSub, hχEquiv⟩ := hEx
      refine ⟨(χ.cond aS'.neg).neg, fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [Form.polFree_neg_iff, Form.polFree_cond_iff, Polarity.dual_dual] using
          ⟨hχFree, ap_polFree hLower ⟨Γ.map condSnd, 0⟩ hS'w⟩
      · intro d a ha
        simp only [Form.polVars_neg_form, Form.polVars_cond, Polarity.dual_dual,
          Set.mem_union] at ha
        rcases ha with ha | ha
        · exact hχSub d ha
        · have hsub := ap_polVars_subset hLower ⟨Γ.map condSnd, 0⟩ hS'w d ha
          rw [Sequent.mem_polVars_iff] at hsub ⊢
          simp only [Multiset.notMem_zero, false_and, exists_false, or_false] at hsub ⊢
          exact polVars_map_condSnd_subset hCond d hsub
      · have haS' : SequentProves G ⟨Γ.map condSnd, {aS'.neg}⟩ := by
          have h := ap_proves_comp hLower ⟨Γ.map condSnd, 0⟩ hS'w
          rw [comp_singleton_left] at h
          exact SequentProves.neg_right h
        have hcmc := ruleCMC_multiset hCMC hne hCond
          (fun ξ hξ ↦ (hχEquiv ξ hξ).2) (fun ξ hξ ↦ (hχEquiv ξ hξ).1) haS'
        rw [comp_singleton_left]
        exact SequentProves.neg_left hcmc
      · intro U hU ⟨d, hd⟩
        rcases mulip_last_is_CMC_or_CN hG d hd with
          ⟨l, _, φ₀', ψ₀', hEq, h₁, h₂, h₃⟩ | ⟨φ₀', ψ₀', hEq⟩
        · obtain ⟨_, hS_eq, hUCond, hU_eq, hSnd, hSuc⟩ := cmc_split_premise hEq h₁ h₂ h₃
          rcases hSuc with ⟨hSuc0, _⟩ | ⟨_, hU_suc⟩
          · exact absurd hSuc0.symm (Multiset.singleton_ne_zero _)
          · obtain ⟨_, hψ₀Free⟩ := polFree_cond_of_mem_succedent hU hU_suc
            obtain ⟨_, hUSndFree⟩ := cmc_polFree_condSnd hU hUCond
            obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
            have hχ_eq1 := SequentProves.cut_singleton (hS_eq a ha).1 (hχEquiv a ha).1
            have hχ_eq2 := SequentProves.cut_singleton (hχEquiv a ha).2 (hS_eq a ha).2
            have hPremU : (Sequent.mk (U.antecedent.map condSnd) {ψ₀'}).PolFree pol.dual p := by
              rw [Sequent.polFree_iff, Polarity.dual_dual]
              exact ⟨hUSndFree, fun ψ hψ ↦ (Multiset.mem_singleton.mp hψ).symm ▸ hψ₀Free⟩
            have hadj := ap_adjoint hLower ⟨Γ.map condSnd, 0⟩ hS'w hPremU
              (by simpa [Sequent.comp_def] using hSnd)
            rw [comp_singleton_right] at hadj
            have hneg := SequentProves.neg_left hadj
            have hCond' : ∀ ξ ∈ (χ.cond aS'.neg) ::ₘ U.antecedent,
                ∃ x y : Form α .conditional, ξ = x.cond y := fun ξ hξ ↦ by
              rcases Multiset.mem_cons.mp hξ with rfl | hξU
              · exact ⟨χ, aS'.neg, rfl⟩
              · exact hUCond ξ hξU
            have hcmc := ruleCMC_multiset hCMC Multiset.cons_ne_zero hCond'
              (fun ξ hξ ↦ Multiset.mem_cons.mp hξ |>.elim (fun h ↦ h ▸ hχ_eq1)
                (fun h ↦ (hU_eq ξ h).1))
              (fun ξ hξ ↦ Multiset.mem_cons.mp hξ |>.elim (fun h ↦ h ▸ hχ_eq2)
                (fun h ↦ (hU_eq ξ h).2))
              (by simpa using hneg)
            rw [comp_singleton_right, hU_suc]
            exact SequentProves.neg_right hcmc
        · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
    · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U hU ⟨d, hd⟩ ↦ ?_⟩
      rcases mulip_last_is_CMC_or_CN hG d hd with
        ⟨l, _, φ₀', ψ₀', hEq, h₁, h₂, h₃⟩ | ⟨φ₀', ψ₀', hEq⟩
      · obtain ⟨_, hS_eq, _, _, _, hSuc⟩ := cmc_split_premise hEq h₁ h₂ h₃
        rcases hSuc with ⟨hSuc0, _⟩ | ⟨_, hU_suc⟩
        · exact absurd hSuc0.symm (Multiset.singleton_ne_zero _)
        · exfalso; apply hEx
          obtain ⟨hφ₀Free, _⟩ := polFree_cond_of_mem_succedent hU hU_suc
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          have haW := weight_condFst_lt_of_mem (S := ⟨Γ, 0⟩) hCond ha
          let χ₀ := ap hLower ⟨0, {condFst a}⟩ haW
          have hχ₀_a1 : SequentProves G ⟨{χ₀}, {condFst a}⟩ :=
            ap_singleton_right_proves hLower haW
          have hφ₀_χ₀ : SequentProves G ⟨{φ₀'}, {χ₀}⟩ :=
            ap_singleton_right_adjoint hLower haW hφ₀Free (hS_eq a ha).1
          refine ⟨χ₀, ap_polFree hLower ⟨0, {condFst a}⟩ haW, fun d x hx ↦ ?_, fun ξ hξ ↦ ?_⟩
          · have hsub : x ∈ (condFst a).polVars d := by
              simpa [polVars_singleton_right] using
                ap_polVars_subset hLower ⟨0, {condFst a}⟩ haW d hx
            exact polVars_condFst_subset (S := ⟨Γ, 0⟩) hCond ha d hsub
          · refine ⟨SequentProves.cut_singleton (hS_eq ξ hξ).2 hφ₀_χ₀, ?_⟩
            exact SequentProves.cut_singleton
              (SequentProves.cut_singleton hχ₀_a1 (hS_eq a ha).2) (hS_eq ξ hξ).1
      · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
  by_cases hOne : (∃ φ₀ ψ₀ : Form α .conditional, Δ = {φ₀.cond ψ₀}) ∧
      ∀ ξ ∈ Γ, ∃ a b : Form α .conditional, ξ = a.cond b
  · rcases hOne with ⟨⟨φ₀, ψ₀, rfl⟩, hCond⟩
    have hT''w : (Sequent.mk {φ₀} 0).weight < (Sequent.mk Γ {φ₀.cond ψ₀}).weight := by
      have h1 := Form.one_le_weight ψ₀
      simp only [Sequent.weight_mk, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
        Multiset.sum_singleton, Form.weight_cond, add_zero]
      omega
    have hS''w : (Sequent.mk (Γ.map condSnd) {ψ₀}).weight <
        (Sequent.mk Γ {φ₀.cond ψ₀}).weight := by
      have hle := weight_map_condSnd_le hCond
      have h1 := Form.one_le_weight φ₀
      simp only [Sequent.weight_mk, Multiset.map_singleton, Multiset.sum_singleton,
        Form.weight_cond]
      omega
    let aT'' := ap hLower ⟨{φ₀}, 0⟩ hT''w
    let aS'' := ap hLower ⟨Γ.map condSnd, {ψ₀}⟩ hS''w
    by_cases hGuard :
        (SequentProves G ⟨{aT''.neg}, {φ₀}⟩ ∧ SequentProves G ⟨{φ₀}, {aT''.neg}⟩) ∧
        (∀ ξ ∈ Γ, SequentProves G ⟨{aT''.neg}, {condFst ξ}⟩ ∧
          SequentProves G ⟨{condFst ξ}, {aT''.neg}⟩)
    · refine ⟨aT''.neg.cond aS'', fun _ ↦ ?_⟩
      rw [isSeqULIPRuleFor_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [Form.polFree_cond_iff, Form.polFree_neg_iff, Polarity.dual_dual] using
          ⟨ap_polFree hLower ⟨{φ₀}, 0⟩ hT''w, ap_polFree hLower ⟨Γ.map condSnd, {ψ₀}⟩ hS''w⟩
      · intro d a ha
        simp only [Form.polVars_cond, Form.polVars_neg_form, Polarity.dual_dual,
          Set.mem_union] at ha
        rcases ha with ha | ha
        · have hsub : a ∈ φ₀.polVars d.dual := by
            simpa [polVars_singleton_left] using ap_polVars_subset hLower ⟨{φ₀}, 0⟩ hT''w d ha
          rw [Sequent.mem_polVars_iff]
          right; refine ⟨φ₀.cond ψ₀, Multiset.mem_singleton_self _, ?_⟩
          rw [Form.polVars_cond]; left; exact hsub
        · have hsub := ap_polVars_subset hLower ⟨Γ.map condSnd, {ψ₀}⟩ hS''w d ha
          rw [Sequent.mem_polVars_iff] at hsub ⊢
          rcases hsub with hsub | ⟨ψ, hψ, haψ⟩
          · left; exact polVars_map_condSnd_subset hCond d hsub
          · rw [Multiset.mem_singleton.mp hψ] at haψ
            right; refine ⟨φ₀.cond ψ₀, Multiset.mem_singleton_self _, ?_⟩
            rw [Form.polVars_cond]; right; exact haψ
      · have haS'' : SequentProves G ⟨(aT''.neg.cond aS'' ::ₘ Γ).map condSnd, {ψ₀}⟩ := by
          have h := ap_proves_comp hLower ⟨Γ.map condSnd, {ψ₀}⟩ hS''w
          rw [comp_singleton_left] at h
          simpa [Multiset.map_cons, condSnd_cond] using h
        have hCond' :
            ∀ ξ ∈ aT''.neg.cond aS'' ::ₘ Γ, ∃ a b : Form α .conditional, ξ = a.cond b :=
          fun ξ hξ ↦ by
            rcases Multiset.mem_cons.mp hξ with rfl | hξΓ
            · exact ⟨aT''.neg, aS'', rfl⟩
            · exact hCond ξ hξΓ
        have hcmc := ruleCMC_multiset hCMC Multiset.cons_ne_zero hCond'
          (fun ξ hξ ↦ by
            rcases Multiset.mem_cons.mp hξ with rfl | hξΓ
            · exact hGuard.1.2
            · exact SequentProves.cut_singleton hGuard.1.2 (hGuard.2 ξ hξΓ).1)
          (fun ξ hξ ↦ by
            rcases Multiset.mem_cons.mp hξ with rfl | hξΓ
            · exact hGuard.1.1
            · exact SequentProves.cut_singleton (hGuard.2 ξ hξΓ).2 hGuard.1.1)
          haS''
        rw [comp_singleton_left]
        exact hcmc
      · intro U hU ⟨d, hd⟩
        rcases mulip_last_is_CMC_or_CN hG d hd with
          ⟨l, _, φ₀', ψ₀', hEq, h₁, h₂, h₃⟩ | ⟨φ₀', ψ₀', hEq⟩
        · obtain ⟨_, _, hUCond, hU_eq, hSnd, hSuc⟩ := cmc_split_premise hEq h₁ h₂ h₃
          rcases hSuc with ⟨hSuc1, hU_suc⟩ | ⟨hSuc0, _⟩
          · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp hSuc1)
            by_cases hUne : U.antecedent = 0
            · exfalso; apply hProv
              have hSU : Sequent.mk Γ {φ₀.cond ψ₀} = (Sequent.mk Γ {φ₀.cond ψ₀}).comp U :=
                Sequent.ext (by simp [hUne]) (by simp [hU_suc])
              exact hSU ▸ ⟨d⟩
            · obtain ⟨_, hUSndFree⟩ := cmc_polFree_condSnd hU hUCond
              have hPremU : (Sequent.mk (U.antecedent.map condSnd) 0).PolFree pol.dual p := by
                rw [Sequent.polFree_iff, Polarity.dual_dual]
                exact ⟨hUSndFree, fun ψ hψ ↦ False.elim (Multiset.notMem_zero ψ hψ)⟩
              have hadj := ap_adjoint hLower ⟨Γ.map condSnd, {ψ₀}⟩ hS''w hPremU
                (by simpa [Sequent.comp_def] using hSnd)
              have hcmc := ruleCMC_multiset hCMC hUne hUCond
                (fun η hη ↦ SequentProves.cut_singleton hGuard.1.1 (hU_eq η hη).1)
                (fun η hη ↦ SequentProves.cut_singleton (hU_eq η hη).2 hGuard.1.2)
                (by simpa [Sequent.comp_def] using hadj)
              simpa [Sequent.comp_def, hU_suc] using hcmc
          · exact absurd hSuc0 (Multiset.singleton_ne_zero _)
        · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
    · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U hU ⟨d, hd⟩ ↦ ?_⟩
      rcases mulip_last_is_CMC_or_CN hG d hd with
        ⟨l, _, φ₀', ψ₀', hEq, h₁, h₂, h₃⟩ | ⟨φ₀', ψ₀', hEq⟩
      · obtain ⟨_, hS_eq, hUCond, hU_eq, _, hSuc⟩ := cmc_split_premise hEq h₁ h₂ h₃
        rcases hSuc with ⟨hSuc1, hU_suc⟩ | ⟨hSuc0, _⟩
        · obtain ⟨rfl, rfl⟩ := Form.cond.inj (Multiset.singleton_inj.mp hSuc1)
          by_cases hUne : U.antecedent = 0
          · exfalso; apply hProv
            have hSU : Sequent.mk Γ {φ₀.cond ψ₀} = (Sequent.mk Γ {φ₀.cond ψ₀}).comp U :=
              Sequent.ext (by simp [hUne]) (by simp [hU_suc])
            exact hSU ▸ ⟨d⟩
          · exfalso; apply hGuard
            obtain ⟨hUFstFree, _⟩ := cmc_polFree_condSnd hU hUCond
            obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hUne
            have h_b : SequentProves G ⟨{aT''.neg}, {condFst b}⟩ :=
              ap_singleton_left_adjoint_neg hLower hT''w (hUFstFree b hb) (hU_eq b hb).1
            have h_neg_φ₀ : SequentProves G ⟨{aT''.neg}, {φ₀}⟩ :=
              SequentProves.cut_singleton h_b (hU_eq b hb).2
            have h_φ₀_neg : SequentProves G ⟨{φ₀}, {aT''.neg}⟩ :=
              ap_singleton_left_proves_neg hLower hT''w
            exact ⟨⟨h_neg_φ₀, h_φ₀_neg⟩, fun ξ hξ ↦
              ⟨SequentProves.cut_singleton h_neg_φ₀ (hS_eq ξ hξ).1,
                SequentProves.cut_singleton (hS_eq ξ hξ).2 h_φ₀_neg⟩⟩
        · exact absurd hSuc0 (Multiset.singleton_ne_zero _)
      · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _
  · refine ⟨Form.bot, fun _ ↦ isSeqULIPRuleFor_bot_of_contra fun U _ ⟨d, hd⟩ ↦ ?_⟩
    rcases mulip_last_is_CMC_or_CN hG d hd with
      ⟨l, _, φ₀', ψ₀', hEq, h₁, h₂, h₃⟩ | ⟨φ₀', ψ₀', hEq⟩
    · obtain ⟨hSCond, _, _, _, _, hSuc⟩ := cmc_split_premise hEq h₁ h₂ h₃
      rcases hSuc with ⟨hSuc1, _⟩ | ⟨hSuc0, _⟩
      · exact absurd ⟨⟨φ₀', ψ₀', hSuc1⟩, hSCond⟩ hOne
      · dsimp only at hSuc0
        by_cases hGne : Γ = 0
        · subst hGne
          have hUU : U = (Sequent.mk (0 : Multiset (Form α .conditional)) Δ).comp U :=
            Sequent.ext (by simp) (by simp [hSuc0])
          exact SequentProves.weaken (hUU ▸ ⟨d⟩) ⟨0, {Form.bot}⟩
        · exact absurd ⟨hSuc0, hGne, hSCond⟩ hZero
    · exact ruleCN_mulip_aux hProv hEq ⟨d⟩ _

/-- `GCMC` has the modal uniform Lyndon interpolation property (Section 4.1.6). -/
theorem hasMULIP_GCMC {α : Type u} : HasMULIP (α := α) .GCMC := hasMULIP_GCMC_or_GCK (Or.inl rfl)

/-- `GCK` has the modal uniform Lyndon interpolation property (Section 4.1.6). -/
theorem hasMULIP_GCK {α : Type u} : HasMULIP (α := α) .GCK := hasMULIP_GCMC_or_GCK (Or.inr rfl)

end CMCAndCK

/-! ### Section 4.1 Main Interpolation Theorems for Basic Conditional Logics -/

section MainTheorems

/-- Basic non-normal conditional sequent calculi `GCE`, `GCEN`, `GCM`, `GCMN`, `GCMC`, and `GCK`
enjoy sequent uniform Lyndon interpolation (Section 4.1). -/
theorem hasSeqULIP_cond_basic {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCE ∨ G = .GCEN ∨ G = .GCM ∨ G = .GCMN ∨ G = .GCMC ∨ G = .GCK) :
    HasSeqULIP (α := α) G := by
  have hW : G.hasWeakening = true := by rcases hG with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine hasSeqULIP_of_hasMULIP hW ?_
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact hasMULIP_GCE | exact hasMULIP_GCEN | exact hasMULIP_GCM
    | exact hasMULIP_GCMN | exact hasMULIP_GCMC | exact hasMULIP_GCK

private lemma hasULIP_cond_of_seq {α : Type u} {G : SequentSystem .conditional}
    (hSeq : HasSeqULIP (α := α) G) :
    HasULIP (CondHilbertSet G.toCondLogic : Set (Form α .conditional)) :=
  (hasSeqULIP_iff_hasULIP_cond G).mp hSeq

private lemma hasUIP_cond_of_ulip {α : Type u} {L : CondLogic}
    (h : HasULIP (CondHilbertSet L : Set (Form α .conditional))) :
    HasUIP (CondHilbertSet L : Set (Form α .conditional)) :=
  h.hasUIP (isLogic_condHilbertSet L)

private lemma hasLIP_cond_of_ulip {α : Type u} {L : CondLogic}
    (h : HasULIP (CondHilbertSet L : Set (Form α .conditional))) :
    HasLIP (CondHilbertSet L : Set (Form α .conditional)) :=
  h.hasLIP (isLogic_condHilbertSet L)

private lemma hasCIP_cond_of_ulip {α : Type u} {L : CondLogic}
    (h : HasULIP (CondHilbertSet L : Set (Form α .conditional))) :
    HasCIP (CondHilbertSet L : Set (Form α .conditional)) :=
  (hasLIP_cond_of_ulip h).hasCIP

/-- Conditional logic $\mathsf{CE}$ has the uniform Lyndon interpolation property (Section 4.1). -/
theorem hasULIP_cond_CE {α : Type u} :
    HasULIP (CondHilbertSet .CE : Set (Form α .conditional)) := by
  simpa using hasULIP_cond_of_seq (hasSeqULIP_cond_basic (G := .GCE) (by simp))

/-- Conditional logic $\mathsf{CEN}$ has the uniform Lyndon interpolation property (Section 4.1). -/
theorem hasULIP_cond_CEN {α : Type u} :
    HasULIP (CondHilbertSet .CEN : Set (Form α .conditional)) := by
  simpa using hasULIP_cond_of_seq (hasSeqULIP_cond_basic (G := .GCEN) (by simp))

/-- Conditional logic $\mathsf{CM}$ has the uniform Lyndon interpolation property (Section 4.1). -/
theorem hasULIP_cond_CM {α : Type u} :
    HasULIP (CondHilbertSet .CM : Set (Form α .conditional)) := by
  simpa using hasULIP_cond_of_seq (hasSeqULIP_cond_basic (G := .GCM) (by simp))

/-- Conditional logic $\mathsf{CMN}$ has the uniform Lyndon interpolation property (Section 4.1). -/
theorem hasULIP_cond_CMN {α : Type u} :
    HasULIP (CondHilbertSet .CMN : Set (Form α .conditional)) := by
  simpa using hasULIP_cond_of_seq (hasSeqULIP_cond_basic (G := .GCMN) (by simp))

/-- Conditional logic $\mathsf{CMC}$ has the uniform Lyndon interpolation property (Section 4.1). -/
theorem hasULIP_cond_CMC {α : Type u} :
    HasULIP (CondHilbertSet .CMC : Set (Form α .conditional)) := by
  simpa using hasULIP_cond_of_seq (hasSeqULIP_cond_basic (G := .GCMC) (by simp))

/-- Conditional logic $\mathsf{CK}$ has the uniform Lyndon interpolation property (Section 4.1). -/
theorem hasULIP_cond_CK {α : Type u} :
    HasULIP (CondHilbertSet .CK : Set (Form α .conditional)) := by
  simpa using hasULIP_cond_of_seq (hasSeqULIP_cond_basic (G := .GCK) (by simp))

/-- Conditional logic $\mathsf{CE}$ has the uniform interpolation property (Section 4.1). -/
theorem hasUIP_cond_CE {α : Type u} : HasUIP (CondHilbertSet .CE : Set (Form α .conditional)) :=
  hasUIP_cond_of_ulip hasULIP_cond_CE

/-- Conditional logic $\mathsf{CEN}$ has the uniform interpolation property (Section 4.1). -/
theorem hasUIP_cond_CEN {α : Type u} : HasUIP (CondHilbertSet .CEN : Set (Form α .conditional)) :=
  hasUIP_cond_of_ulip hasULIP_cond_CEN

/-- Conditional logic $\mathsf{CM}$ has the uniform interpolation property (Section 4.1). -/
theorem hasUIP_cond_CM {α : Type u} : HasUIP (CondHilbertSet .CM : Set (Form α .conditional)) :=
  hasUIP_cond_of_ulip hasULIP_cond_CM

/-- Conditional logic $\mathsf{CMN}$ has the uniform interpolation property (Section 4.1). -/
theorem hasUIP_cond_CMN {α : Type u} : HasUIP (CondHilbertSet .CMN : Set (Form α .conditional)) :=
  hasUIP_cond_of_ulip hasULIP_cond_CMN

/-- Conditional logic $\mathsf{CMC}$ has the uniform interpolation property (Section 4.1). -/
theorem hasUIP_cond_CMC {α : Type u} : HasUIP (CondHilbertSet .CMC : Set (Form α .conditional)) :=
  hasUIP_cond_of_ulip hasULIP_cond_CMC

/-- Conditional logic $\mathsf{CK}$ has the uniform interpolation property (Section 4.1). -/
theorem hasUIP_cond_CK {α : Type u} : HasUIP (CondHilbertSet .CK : Set (Form α .conditional)) :=
  hasUIP_cond_of_ulip hasULIP_cond_CK

/-- Conditional logic $\mathsf{CE}$ has the Lyndon interpolation property (Section 4.1). -/
theorem hasLIP_cond_CE {α : Type u} : HasLIP (CondHilbertSet .CE : Set (Form α .conditional)) :=
  hasLIP_cond_of_ulip hasULIP_cond_CE

/-- Conditional logic $\mathsf{CEN}$ has the Lyndon interpolation property (Section 4.1). -/
theorem hasLIP_cond_CEN {α : Type u} : HasLIP (CondHilbertSet .CEN : Set (Form α .conditional)) :=
  hasLIP_cond_of_ulip hasULIP_cond_CEN

/-- Conditional logic $\mathsf{CM}$ has the Lyndon interpolation property (Section 4.1). -/
theorem hasLIP_cond_CM {α : Type u} : HasLIP (CondHilbertSet .CM : Set (Form α .conditional)) :=
  hasLIP_cond_of_ulip hasULIP_cond_CM

/-- Conditional logic $\mathsf{CMN}$ has the Lyndon interpolation property (Section 4.1). -/
theorem hasLIP_cond_CMN {α : Type u} : HasLIP (CondHilbertSet .CMN : Set (Form α .conditional)) :=
  hasLIP_cond_of_ulip hasULIP_cond_CMN

/-- Conditional logic $\mathsf{CMC}$ has the Lyndon interpolation property (Section 4.1). -/
theorem hasLIP_cond_CMC {α : Type u} : HasLIP (CondHilbertSet .CMC : Set (Form α .conditional)) :=
  hasLIP_cond_of_ulip hasULIP_cond_CMC

/-- Conditional logic $\mathsf{CK}$ has the Lyndon interpolation property (Section 4.1). -/
theorem hasLIP_cond_CK {α : Type u} : HasLIP (CondHilbertSet .CK : Set (Form α .conditional)) :=
  hasLIP_cond_of_ulip hasULIP_cond_CK

/-- Conditional logic $\mathsf{CE}$ has the Craig interpolation property (Section 4.1). -/
theorem hasCIP_cond_CE {α : Type u} : HasCIP (CondHilbertSet .CE : Set (Form α .conditional)) :=
  hasCIP_cond_of_ulip hasULIP_cond_CE

/-- Conditional logic $\mathsf{CEN}$ has the Craig interpolation property (Section 4.1). -/
theorem hasCIP_cond_CEN {α : Type u} : HasCIP (CondHilbertSet .CEN : Set (Form α .conditional)) :=
  hasCIP_cond_of_ulip hasULIP_cond_CEN

/-- Conditional logic $\mathsf{CM}$ has the Craig interpolation property (Section 4.1). -/
theorem hasCIP_cond_CM {α : Type u} : HasCIP (CondHilbertSet .CM : Set (Form α .conditional)) :=
  hasCIP_cond_of_ulip hasULIP_cond_CM

/-- Conditional logic $\mathsf{CMN}$ has the Craig interpolation property (Section 4.1). -/
theorem hasCIP_cond_CMN {α : Type u} : HasCIP (CondHilbertSet .CMN : Set (Form α .conditional)) :=
  hasCIP_cond_of_ulip hasULIP_cond_CMN

/-- Conditional logic $\mathsf{CMC}$ has the Craig interpolation property (Section 4.1). -/
theorem hasCIP_cond_CMC {α : Type u} : HasCIP (CondHilbertSet .CMC : Set (Form α .conditional)) :=
  hasCIP_cond_of_ulip hasULIP_cond_CMC

/-- Conditional logic $\mathsf{CK}$ has the Craig interpolation property (Section 4.1). -/
theorem hasCIP_cond_CK {α : Type u} : HasCIP (CondHilbertSet .CK : Set (Form α .conditional)) :=
  hasCIP_cond_of_ulip hasULIP_cond_CK

end MainTheorems

end Papers.arxiv_2208_05202
