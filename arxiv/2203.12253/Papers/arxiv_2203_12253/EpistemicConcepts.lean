module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.KnowHowInqEquiv

/-!
# Epistemic Interpretation of Inquisitive Semantics (`arXiv:2203.12253`, Section 5)

Epistemic characterizations of informativeness, questions, inquisitiveness, and statements in
$\mathbf{DELKh}$, absolute questions and statements via full models and validity, closure of
relative statements under propositional connectives (atoms, falsum, conjunction, implication)
and disjunction-free (`IsStandard`) formulas, the epistemic decomposition of inquisitive support
via non-inquisitiveness and non-informativeness, and concrete semantic witnesses across all four
inquisitive/informative quadrants.

## Main declarations

- Informativeness & questions:
  `Papers.arxiv_2203_12253.InfoModel.isInformative_iff_validInModel_neg_k`,
  `Papers.arxiv_2203_12253.InfoModel.isQuestion_iff_validInModel_k`.
- Inquisitiveness & statements:
  `Papers.arxiv_2203_12253.InfoModel.isInquisitive_iff_validInModel_kHat_dia`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_iff_validInModel_k_box`,
  `Papers.arxiv_2203_12253.InfoModel.IsStatement.validInModel_k_biimp_kh`.
- Absolute questions & statements: `Papers.arxiv_2203_12253.IsAbsQuestion`,
  `Papers.arxiv_2203_12253.isAbsQuestion_def`, `Papers.arxiv_2203_12253.isAbsQuestion_iff`,
  `Papers.arxiv_2203_12253.isAbsQuestion_iff_fullModel`,
  `Papers.arxiv_2203_12253.isAbsQuestion_iff_valid_k`,
  `Papers.arxiv_2203_12253.isAbsQuestion_iff_taut`, `Papers.arxiv_2203_12253.IsAbsStatement`,
  `Papers.arxiv_2203_12253.isAbsStatement_def`, `Papers.arxiv_2203_12253.isAbsStatement_iff`,
  `Papers.arxiv_2203_12253.isAbsStatement_iff_fullModel`,
  `Papers.arxiv_2203_12253.isAbsStatement_iff_forall_isStatement`,
  `Papers.arxiv_2203_12253.isAbsStatement_iff_valid_k_imp_kh`,
  `Papers.arxiv_2203_12253.isAbsStatement_iff_valid_k_biimp_kh`.
- Statement closure & disjunction-free formulas:
  `Papers.arxiv_2203_12253.InfoModel.isStatement_var`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_bot`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_and`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_imp`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_neg`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_top`,
  `Papers.arxiv_2203_12253.InfoModel.isStatement_of_isStandard`,
  `Papers.arxiv_2203_12253.isAbsStatement_of_isStandard`.
- Support, inquisitiveness, and informativeness:
  `Papers.arxiv_2203_12253.valid_kh_biimp_k_and_k_box_k_imp_kh`,
  `Papers.arxiv_2203_12253.InfoModel.supports_iff_not_isInquisitive_and_not_isInformative`,
  `Papers.arxiv_2203_12253.InfoModel.supports_iff_isQuestion_and_isStatement`,
  `Papers.arxiv_2203_12253.InfoModel.supports_of_not_isInquisitive_of_not_isInformative`.
- Concrete semantic witnesses: witnesses on `twoWorldCountermodel` and `InfoModel.fullModel`.

## Source correspondence

Corresponds to Section 5 (, L1580–1737) of
`main.tex`:
- Epistemic characterization of informativeness and questions (, L1623–1624):
  `InfoModel.isInformative_iff_validInModel_neg_k`, `InfoModel.isQuestion_iff_validInModel_k`.
- Epistemic characterization of inquisitiveness and statements (, L1638–1641):
  `InfoModel.isInquisitive_iff_validInModel_kHat_dia`,
  `InfoModel.isStatement_iff_validInModel_k_box`, `InfoModel.IsStatement.validInModel_k_biimp_kh`.
- Absolute questions and statements (, L1698–1702):
  `IsAbsQuestion`, `isAbsQuestion_iff_fullModel`, `isAbsQuestion_iff_valid_k`,
  `isAbsQuestion_iff_taut`, `IsAbsStatement`, `isAbsStatement_iff_fullModel`,
  `isAbsStatement_iff_forall_isStatement`, `isAbsStatement_iff_valid_k_imp_kh`,
  `isAbsStatement_iff_valid_k_biimp_kh`.
- Statement closure under atoms, falsum, conjunction, and implication (L1705–1713):
  `InfoModel.isStatement_var`, `InfoModel.isStatement_bot`, `InfoModel.isStatement_and`,
  `InfoModel.isStatement_imp`.
- Disjunction-free formulas are statements (, L1725–1727):
  `InfoModel.isStatement_of_isStandard`, `isAbsStatement_of_isStandard`.
- Support, inquisitiveness, and informativeness (L1731–1733):
  `InfoModel.supports_iff_not_isInquisitive_and_not_isInformative`,
  `InfoModel.supports_iff_isQuestion_and_isStatement`,
  `InfoModel.supports_of_not_isInquisitive_of_not_isInformative`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Informativeness, Questions, Inquisitiveness, and Statements -/

namespace InfoModel

section EpistemicCharacterizations

variable {P : Type u} {W : Type w}

/-- Classical satisfaction of `ofIntFormula α` at `w` equals singleton support `{w} ⊩ α`. -/
lemma satisfies_ofIntFormula_iff_supports_singleton (M : InfoModel P W) (w : W)
    (α : IntFormula P) :
    (DELKhFormula.ofIntFormula α).Satisfies M w ↔ M.Supports {w} α := by
  rw [DELKhFormula.satisfies_ofIntFormula_iff_eval, InfoModel.supports_singleton_iff_eval]

private lemma validInModel_neg_k_iff_exists_not_satisfies (M : InfoModel P W)
    (φ : DELKhFormula P) :
    (DELKhFormula.k φ).neg.ValidInModel M ↔ ∃ w ∈ M.worlds, ¬ φ.Satisfies M w := by
  rw [DELKhFormula.validInModel_iff]
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hn⟩ _ _ ↦ ?_⟩
  · have h0 := h M.nonempty.some M.nonempty.some_mem
    rw [DELKhFormula.satisfies_neg, DELKhFormula.satisfies_k] at h0
    push Not at h0
    exact h0
  · rw [DELKhFormula.satisfies_neg, DELKhFormula.satisfies_k]
    exact fun hk ↦ hn (hk w hw)

/-- Model validity of `K φ` equals satisfaction of `φ` at every world of `M`. -/
lemma validInModel_k_iff_forall_satisfies (M : InfoModel P W) (φ : DELKhFormula P) :
    (DELKhFormula.k φ).ValidInModel M ↔ ∀ w ∈ M.worlds, φ.Satisfies M w := by
  rw [DELKhFormula.validInModel_iff]
  refine ⟨fun h w hw ↦ ?_, fun h _ _ ↦ ?_⟩
  · have h0 := h M.nonempty.some M.nonempty.some_mem
    rw [DELKhFormula.satisfies_k] at h0
    exact h0 w hw
  · rw [DELKhFormula.satisfies_k]
    exact h

private lemma validInModel_kHat_dia_iff (M : InfoModel P W) (φ : DELKhFormula P) :
    (DELKhFormula.kHat (.dia φ)).ValidInModel M ↔
      ∃ M' : InfoModel P W, M'.IsSubmodel M ∧ ∃ v ∈ M'.worlds, φ.Satisfies M' v := by
  rw [DELKhFormula.validInModel_iff]
  refine ⟨fun h ↦ ?_, fun ⟨M', hsub, v, hv', hsat⟩ _ _ ↦ ?_⟩
  · have h0 := h M.nonempty.some M.nonempty.some_mem
    rw [DELKhFormula.satisfies_kHat] at h0
    obtain ⟨v, _, hdia⟩ := h0
    rw [DELKhFormula.satisfies_dia] at hdia
    obtain ⟨M', hsub, hv', hsat⟩ := hdia
    exact ⟨M', hsub, v, hv', hsat⟩
  · rw [DELKhFormula.satisfies_kHat]
    refine ⟨v, (isSubmodel_iff.mp hsub).1 hv', ?_⟩
    rw [DELKhFormula.satisfies_dia]
    exact ⟨M', hsub, hv', hsat⟩

private lemma validInModel_k_box_iff (M : InfoModel P W) (ψ : DELKhFormula P) :
    (DELKhFormula.k (.box ψ)).ValidInModel M ↔
      ∀ M' : InfoModel P W, M'.IsSubmodel M → ∀ v ∈ M'.worlds, ψ.Satisfies M' v := by
  rw [DELKhFormula.validInModel_iff]
  refine ⟨fun h M' hsub v hv' ↦ ?_, fun h _ _ ↦ ?_⟩
  · have h0 := h M.nonempty.some M.nonempty.some_mem
    rw [DELKhFormula.satisfies_k] at h0
    have hbox := h0 v ((isSubmodel_iff.mp hsub).1 hv')
    rw [DELKhFormula.satisfies_box] at hbox
    exact hbox M' hsub hv'
  · rw [DELKhFormula.satisfies_k]
    intro v _
    rw [DELKhFormula.satisfies_box]
    exact fun M' hsub hv' ↦ h M' hsub v hv'

/-- **Proposition (, informativeness)**: `α` is informative in `M` if and
only if `M ⊨ ¬ K α`. -/
theorem isInformative_iff_validInModel_neg_k (M : InfoModel P W) (α : IntFormula P) :
    M.IsInformative α ↔ (DELKhFormula.k (.ofIntFormula α)).neg.ValidInModel M := by
  rw [isInformative_iff, validInModel_neg_k_iff_exists_not_satisfies]
  refine ⟨fun ⟨w, hw, hnot⟩ ↦ ⟨w, hw, fun hsat ↦ ?_⟩,
    fun ⟨w, hw, hnsat⟩ ↦ ⟨w, hw, fun s hs hws ↦ ?_⟩⟩
  · have hsup : M.Supports {w} α :=
      (satisfies_ofIntFormula_iff_supports_singleton M w α).mp hsat
    obtain ⟨t, hwt, htalt⟩ :=
      M.exists_isAlternative_superset α (Set.singleton_subset_iff.mpr hw) hsup
    exact hnot t htalt (hwt rfl)
  · have hsup : M.Supports s α := (isAlternative_iff.mp hs).1.2
    exact hnsat ((satisfies_ofIntFormula_iff_supports_singleton M w α).mpr
      (hsup.anti (Set.singleton_subset_iff.mpr hws)))

/-- **Proposition (, question)**: `α` is a question in `M` if and only if
`M ⊨ K α`. -/
theorem isQuestion_iff_validInModel_k (M : InfoModel P W) (α : IntFormula P) :
    M.IsQuestion α ↔ (DELKhFormula.k (.ofIntFormula α)).ValidInModel M := by
  rw [isQuestion_iff, isInformative_iff_validInModel_neg_k,
    validInModel_neg_k_iff_exists_not_satisfies, validInModel_k_iff_forall_satisfies]
  push Not
  rfl

/-- **Proposition (, inquisitiveness)**: `α` is inquisitive in `M` if and
only if `M ⊨ K̂ ◇ (K α ∧ ¬ Kh α)`. -/
theorem isInquisitive_iff_validInModel_kHat_dia (M : InfoModel P W) (α : IntFormula P) :
    M.IsInquisitive α ↔
      (DELKhFormula.kHat
        (.dia ((DELKhFormula.k (.ofIntFormula α)).and
          (DELKhFormula.kh α).neg))).ValidInModel M := by
  rw [isInquisitive_iff, validInModel_kHat_dia_iff]
  refine ⟨fun ⟨s₁, s₂, hne, halt₁, halt₂⟩ ↦ ?_, fun ⟨M', hsub, v, hv', hsat⟩ ↦ ?_⟩
  · have h1 := isAlternative_iff.mp halt₁
    have h2 := isAlternative_iff.mp halt₂
    have hnot12 : ¬ s₁ ⊆ s₂ :=
      fun h12 ↦ hne (Set.Subset.antisymm h12 (h1.2 s₂ h2.1.1 h2.1.2 h12))
    have hs1ne : s₁.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hnot12 (hemp ▸ Set.empty_subset s₂)
    let s : Set W := s₁ ∪ s₂
    have hsne : s.Nonempty := let ⟨w, hw⟩ := hs1ne; ⟨w, Or.inl hw⟩
    have hsM : s ⊆ M.worlds := Set.union_subset h1.1.1 h2.1.1
    let M' : InfoModel P W := M.restrict s hsne
    refine ⟨M', isSubmodel_restrict hsM hsne, hsne.some, hsne.some_mem, ?_⟩
    rw [DELKhFormula.satisfies_and, DELKhFormula.satisfies_k, DELKhFormula.satisfies_neg]
    refine ⟨fun u hu ↦ ?_, fun hkh ↦ ?_⟩
    · have hu' : u ∈ s₁ ∪ s₂ := hu
      have hsupu : M.Supports {u} α := by
        rcases hu' with hu1 | hu2
        · exact h1.1.2.anti (Set.singleton_subset_iff.mpr hu1)
        · exact h2.1.2.anti (Set.singleton_subset_iff.mpr hu2)
      refine (satisfies_ofIntFormula_iff_supports_singleton M' u α).mpr ?_
      exact (supports_eq_of_eqOn (fun _ _ ↦ restrict_val M s hsne ▸ rfl) α).mpr hsupu
    · have hsupM' : M'.Supports M'.worlds α :=
        (satisfies_kh_iff_supports_worlds M' hsne.some α).mp hkh
      have hsups : M.Supports s α := (supports_restrict_iff M s hsne α).mp hsupM'
      have hs21 : s₂ ⊆ s₁ :=
        Set.Subset.trans Set.subset_union_right (h1.2 s hsM hsups Set.subset_union_left)
      exact hne (Set.Subset.antisymm (h2.2 s₁ h1.1.1 h1.1.2 hs21) hs21)
  · rw [DELKhFormula.satisfies_and, DELKhFormula.satisfies_k, DELKhFormula.satisfies_neg] at hsat
    obtain ⟨hk, hnkh⟩ := hsat
    have hsub' := isSubmodel_iff.mp hsub
    have hsup_pt : ∀ u ∈ M'.worlds, M.Supports {u} α := fun u hu ↦ by
      have hM'u : M'.Supports {u} α :=
        (satisfies_ofIntFormula_iff_supports_singleton M' u α).mp (hk u hu)
      exact (supports_eq_of_eqOn (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact hsub'.2 u hu) α).mp hM'u
    obtain ⟨t₁, _, ht₁⟩ :=
      M.exists_isAlternative_superset α (Set.singleton_subset_iff.mpr (hsub'.1 hv')) (hsup_pt v hv')
    have hnot_sub : ¬ M'.worlds ⊆ t₁ := by
      intro hMt₁
      have ht₁sup := (isAlternative_iff.mp ht₁).1.2
      have hMsup : M.Supports M'.worlds α := ht₁sup.anti hMt₁
      have hM'sup : M'.Supports M'.worlds α := (supports_eq_of_eqOn hsub'.2 α).mpr hMsup
      exact hnkh ((satisfies_kh_iff_supports_worlds M' v α).mpr hM'sup)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨u, huM', hunt₁⟩ := hnot_sub
    obtain ⟨t₂, hut₂, ht₂⟩ := M.exists_isAlternative_superset α
      (Set.singleton_subset_iff.mpr (hsub'.1 huM')) (hsup_pt u huM')
    exact ⟨t₁, t₂, fun heq ↦ hunt₁ (heq ▸ hut₂ rfl), ht₁, ht₂⟩

/-- **Proposition (, statement)**: `α` is a statement in `M` if and only if
`M ⊨ K □ (K α → Kh α)`. -/
theorem isStatement_iff_validInModel_k_box (M : InfoModel P W) (α : IntFormula P) :
    M.IsStatement α ↔
      (DELKhFormula.k (.box ((DELKhFormula.k (.ofIntFormula α)).imp (.kh α)))).ValidInModel M := by
  rw [isStatement_iff, isInquisitive_iff_validInModel_kHat_dia,
    validInModel_kHat_dia_iff, validInModel_k_box_iff]
  simp only [DELKhFormula.satisfies_and, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_imp]
  push Not
  rfl

/-- If `α` is a statement in `M`, then `M ⊨ K α ↔ Kh α`. -/
theorem IsStatement.validInModel_k_biimp_kh {M : InfoModel P W} {α : IntFormula P}
    (h : M.IsStatement α) :
    ((DELKhFormula.k (.ofIntFormula α)).biimp (.kh α)).ValidInModel M := by
  rw [isStatement_iff_validInModel_k_box, validInModel_k_box_iff] at h
  rw [DELKhFormula.validInModel_iff]
  intro w hw
  rw [DELKhFormula.satisfies_biimp]
  refine ⟨fun hk ↦ ?_, fun hkh ↦ ?_⟩
  · have himp := h M (IsSubmodel.refl M) w hw
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp hk
  · have hv := DELKhFormula.valid_univ (valid_kh_imp_k α) W M w hw
    rw [DELKhFormula.satisfies_imp] at hv
    exact hv hkh

end EpistemicCharacterizations

end InfoModel

/-! ### Absolute Questions and Statements -/

section AbsoluteConcepts

variable {P : Type u}

/-- `α` is an *absolute question* if it is a question in every full information model over
`Type u`. -/
def IsAbsQuestion (α : IntFormula P) : Prop :=
  ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.IsQuestion α

lemma isAbsQuestion_def (α : IntFormula P) :
    IsAbsQuestion α = ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.IsQuestion α := rfl

lemma isAbsQuestion_iff {α : IntFormula P} :
    IsAbsQuestion α ↔ ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.IsQuestion α := Iff.rfl

private lemma fullModel_isQuestion_imp_taut (α : IntFormula P)
    (hfull : (InfoModel.fullModel P).IsQuestion α) :
    ∀ v : PropAssignment P, α.eval v = true := by
  rw [InfoModel.isQuestion_iff_validInModel_k,
    InfoModel.validInModel_k_iff_forall_satisfies] at hfull
  intro v
  let S : Set P := {p | v p = true}
  have hsat := hfull S (by rw [InfoModel.fullModel_worlds]; trivial)
  rw [DELKhFormula.satisfies_ofIntFormula_iff_eval] at hsat
  have hto : (InfoModel.fullModel P).toAssignment S = v := by
    ext p
    exact Bool.eq_iff_iff.mpr <| by
      rw [InfoModel.toAssignment_eq_true_iff, InfoModel.fullModel_val]
      rfl
  rwa [hto] at hsat

/-- **Proposition (, question vs. tautology)**: `α` is an absolute question
if and only if `α` is a classical propositional tautology. -/
theorem isAbsQuestion_iff_taut (α : IntFormula P) :
    IsAbsQuestion α ↔ ∀ v : PropAssignment P, α.eval v = true := by
  refine ⟨fun h ↦ fullModel_isQuestion_imp_taut α
      (h (Set P) (InfoModel.fullModel P) (InfoModel.isFull_fullModel P)),
    fun htaut W M _ ↦ ?_⟩
  rw [InfoModel.isQuestion_iff_validInModel_k, InfoModel.validInModel_k_iff_forall_satisfies]
  intro w _
  rw [DELKhFormula.satisfies_ofIntFormula_iff_eval]
  exact htaut (M.toAssignment w)

/-- **Proposition (, full-model question)**: `α` is an absolute question if
and only if `α` is a question in `InfoModel.fullModel P`. -/
theorem isAbsQuestion_iff_fullModel (α : IntFormula P) :
    IsAbsQuestion α ↔ (InfoModel.fullModel P).IsQuestion α :=
  ⟨fun h ↦ h (Set P) (InfoModel.fullModel P) (InfoModel.isFull_fullModel P),
    fun h ↦ (isAbsQuestion_iff_taut α).mpr (fullModel_isQuestion_imp_taut α h)⟩

/-- **Proposition (, question vs. `⊨ K α`)**: `α` is an absolute question
if and only if `K α` is valid in $\mathbf{DELKh}$. -/
theorem isAbsQuestion_iff_valid_k (α : IntFormula P) :
    IsAbsQuestion α ↔ (DELKhFormula.k (.ofIntFormula α)).Valid := by
  rw [isAbsQuestion_iff_taut, DELKhFormula.valid_iff]
  refine ⟨fun htaut W M w _ ↦ ?_, fun hv v ↦ ?_⟩
  · rw [DELKhFormula.satisfies_k]
    intro u _
    rw [DELKhFormula.satisfies_ofIntFormula_iff_eval]
    exact htaut (M.toAssignment u)
  · have hfull : (InfoModel.fullModel P).IsQuestion α := by
      rw [InfoModel.isQuestion_iff_validInModel_k, DELKhFormula.validInModel_iff]
      intro S _
      exact hv (Set P) (InfoModel.fullModel P) S (by rw [InfoModel.fullModel_worlds]; trivial)
    exact fullModel_isQuestion_imp_taut α hfull v

/-- `α` is an *absolute statement* if it is a statement in every full information model over
`Type u`. -/
def IsAbsStatement (α : IntFormula P) : Prop :=
  ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.IsStatement α

lemma isAbsStatement_def (α : IntFormula P) :
    IsAbsStatement α = ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.IsStatement α := rfl

lemma isAbsStatement_iff {α : IntFormula P} :
    IsAbsStatement α ↔ ∀ (W : Type u) (M : InfoModel P W), M.IsFull → M.IsStatement α := Iff.rfl

private lemma fullModel_isStatement_imp_valid_k_imp_kh (α : IntFormula P)
    (hfull : (InfoModel.fullModel P).IsStatement α) :
    ((DELKhFormula.k (.ofIntFormula α)).imp (.kh α)).Valid := by
  rw [InfoModel.isStatement_iff_validInModel_k_box, InfoModel.validInModel_k_box_iff] at hfull
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_imp]
  intro hk
  have hk_val : (DELKhFormula.k (.ofIntFormula α)).Satisfies M.valModel (M.val w) :=
    (DELKhFormula.satisfies_valModel_iff hw _).mpr hk
  have hsub : M.valModel.IsSubmodel (InfoModel.fullModel P) := by
    rw [InfoModel.isSubmodel_iff]
    refine ⟨?_, fun S _ ↦ ?_⟩
    · rw [InfoModel.fullModel_worlds]
      exact Set.subset_univ _
    · rw [InfoModel.valModel_val, InfoModel.fullModel_val]
  have hw_val : M.val w ∈ M.valModel.worlds := by
    rw [InfoModel.valModel_worlds]
    exact Set.mem_image_of_mem M.val hw
  have himp := hfull M.valModel hsub (M.val w) hw_val
  rw [DELKhFormula.satisfies_imp] at himp
  exact (DELKhFormula.satisfies_valModel_iff hw (.kh α)).mp (himp hk_val)

private lemma valid_k_imp_kh_imp_isStatement {α : IntFormula P}
    (hv : ((DELKhFormula.k (.ofIntFormula α)).imp (.kh α)).Valid)
    (W : Type w) (M : InfoModel P W) : M.IsStatement α := by
  rw [InfoModel.isStatement_iff_validInModel_k_box, InfoModel.validInModel_k_box_iff]
  intro M' _ v hv'
  exact DELKhFormula.valid_univ hv W M' v hv'

/-- **Proposition (, full-model statement)**: `α` is an absolute statement
if and only if `α` is a statement in `InfoModel.fullModel P`. -/
theorem isAbsStatement_iff_fullModel (α : IntFormula P) :
    IsAbsStatement α ↔ (InfoModel.fullModel P).IsStatement α :=
  ⟨fun h ↦ h (Set P) (InfoModel.fullModel P) (InfoModel.isFull_fullModel P),
    fun h W M _ ↦
      valid_k_imp_kh_imp_isStatement (fullModel_isStatement_imp_valid_k_imp_kh α h) W M⟩

/-- **Proposition (, arbitrary-model statement)**: `α` is an absolute
statement if and only if `α` is a statement in every model `M`. -/
theorem isAbsStatement_iff_forall_isStatement (α : IntFormula P) :
    IsAbsStatement α ↔ ∀ (W : Type u) (M : InfoModel P W), M.IsStatement α :=
  ⟨fun h W M ↦ valid_k_imp_kh_imp_isStatement
      (fullModel_isStatement_imp_valid_k_imp_kh α
        (h (Set P) (InfoModel.fullModel P) (InfoModel.isFull_fullModel P))) W M,
    fun h W M _ ↦ h W M⟩

/-- **Proposition (, statement vs. `⊨ K α → Kh α`)**: `α` is an absolute
statement if and only if `K α → Kh α` is valid in $\mathbf{DELKh}$. -/
theorem isAbsStatement_iff_valid_k_imp_kh (α : IntFormula P) :
    IsAbsStatement α ↔ ((DELKhFormula.k (.ofIntFormula α)).imp (.kh α)).Valid :=
  ⟨fun h ↦ fullModel_isStatement_imp_valid_k_imp_kh α
      (h (Set P) (InfoModel.fullModel P) (InfoModel.isFull_fullModel P)),
    fun hv W M _ ↦ valid_k_imp_kh_imp_isStatement hv W M⟩

/-- **Proposition (, statement vs. `⊨ K α ↔ Kh α`)**: `α` is an absolute
statement if and only if `K α ↔ Kh α` is valid in $\mathbf{DELKh}$. -/
theorem isAbsStatement_iff_valid_k_biimp_kh (α : IntFormula P) :
    IsAbsStatement α ↔ ((DELKhFormula.k (.ofIntFormula α)).biimp (.kh α)).Valid := by
  rw [isAbsStatement_iff_valid_k_imp_kh]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [DELKhFormula.valid_iff]
    intro W M w hw
    rw [DELKhFormula.satisfies_biimp]
    refine ⟨?_, ?_⟩
    · have himp := DELKhFormula.valid_iff.mp hv W M w hw
      rw [DELKhFormula.satisfies_imp] at himp
      exact himp
    · have hkh := DELKhFormula.valid_iff.mp (valid_kh_imp_k α) W M w hw
      rw [DELKhFormula.satisfies_imp] at hkh
      exact hkh
  · rw [DELKhFormula.valid_iff]
    intro W M w hw
    have hbi := DELKhFormula.valid_iff.mp hv W M w hw
    rw [DELKhFormula.satisfies_biimp] at hbi
    rw [DELKhFormula.satisfies_imp]
    exact hbi.1

end AbsoluteConcepts

/-! ### Statement Closure and Disjunction-Free Formulas (L1705–1713, ) -/

namespace InfoModel

section StatementClosure

variable {P : Type u} {W : Type w}

/-- Every atomic proposition `var p` is a statement in any model `M` (L1708). -/
theorem isStatement_var (M : InfoModel P W) (p : P) : M.IsStatement (.var p) := by
  rw [isStatement_iff_validInModel_k_box, validInModel_k_box_iff]
  intro M' _ v hv' hk
  have hbi := DELKhFormula.valid_univ (valid_kh_var_biimp_k_var p) W M' v hv'
  rw [DELKhFormula.satisfies_biimp] at hbi
  exact hbi.mpr hk

/-- Falsum `bot` is a statement in any model `M` (L1709). -/
theorem isStatement_bot (M : InfoModel P W) : M.IsStatement .bot := by
  rw [isStatement_iff_validInModel_k_box, validInModel_k_box_iff]
  intro M' _ v hv' hk
  rw [DELKhFormula.satisfies_k] at hk
  exact (hk v hv').elim

/-- Conjunction preserves statements in any model `M` (L1710). -/
theorem isStatement_and {M : InfoModel P W} {α β : IntFormula P}
    (hα : M.IsStatement α) (hβ : M.IsStatement β) : M.IsStatement (α.and β) := by
  rw [isStatement_iff_validInModel_k_box, validInModel_k_box_iff] at hα hβ ⊢
  intro M' hsub v hv' hk
  rw [DELKhFormula.satisfies_k] at hk
  have hkα : (DELKhFormula.k (.ofIntFormula α)).Satisfies M' v := by
    rw [DELKhFormula.satisfies_k]
    intro u hu'
    have hu := hk u hu'
    rw [DELKhFormula.ofIntFormula_and, DELKhFormula.satisfies_and] at hu
    exact hu.1
  have hkβ : (DELKhFormula.k (.ofIntFormula β)).Satisfies M' v := by
    rw [DELKhFormula.satisfies_k]
    intro u hu'
    have hu := hk u hu'
    rw [DELKhFormula.ofIntFormula_and, DELKhFormula.satisfies_and] at hu
    exact hu.2
  have hkhα := hα M' hsub v hv' hkα
  have hkhβ := hβ M' hsub v hv' hkβ
  have hand := DELKhFormula.valid_univ (valid_kh_and_biimp_kh_and_kh α β) W M' v hv'
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and] at hand
  exact hand.mpr ⟨hkhα, hkhβ⟩

/-- Implication with a statement consequent is a statement in any model `M` (L1711). -/
theorem isStatement_imp {M : InfoModel P W} (α : IntFormula P) {β : IntFormula P}
    (hβ : M.IsStatement β) : M.IsStatement (α.imp β) := by
  rw [isStatement_iff_validInModel_k_box, validInModel_k_box_iff] at hβ ⊢
  intro M' hsub v hv' hk
  have hv_red := DELKhFormula.valid_univ (valid_kh_imp_biimp_k_box_imp α β) W M' v hv'
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_k] at hv_red
  refine hv_red.mpr fun u hu' ↦ ?_
  rw [DELKhFormula.satisfies_box]
  intro M'' hsub'' hu''
  rw [DELKhFormula.satisfies_imp]
  intro hkhα
  have hkα : (DELKhFormula.k (.ofIntFormula α)).Satisfies M'' u := by
    have himp := DELKhFormula.valid_univ (valid_kh_imp_k α) W M'' u hu''
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp hkhα
  rw [DELKhFormula.satisfies_k] at hk hkα
  have hkβ : (DELKhFormula.k (.ofIntFormula β)).Satisfies M'' u := by
    rw [DELKhFormula.satisfies_k]
    intro z hz''
    have hz' : z ∈ M'.worlds := (isSubmodel_iff.mp hsub'').1 hz''
    have himp_M' := hk z hz'
    rw [DELKhFormula.ofIntFormula_imp, DELKhFormula.satisfies_imp] at himp_M'
    have hval_eq : M''.val z = M'.val z := (isSubmodel_iff.mp hsub'').2 z hz''
    have hα_M' : (DELKhFormula.ofIntFormula α).Satisfies M' z := by
      have hα_M'' := (satisfies_ofIntFormula_iff_nonempty_actualRes M'' z α).mp (hkα z hz'')
      rw [satisfies_ofIntFormula_iff_nonempty_actualRes]
      rwa [← actualRes_eq_of_val_eq hval_eq α]
    have hβ_M' := himp_M' hα_M'
    rw [satisfies_ofIntFormula_iff_nonempty_actualRes] at hβ_M' ⊢
    rwa [actualRes_eq_of_val_eq hval_eq β]
  exact hβ M'' (hsub''.trans hsub) u hu'' hkβ

/-- Every negated formula `α.neg` is a statement in any model `M`. -/
theorem isStatement_neg (M : InfoModel P W) (α : IntFormula P) : M.IsStatement α.neg := by
  rw [IntFormula.neg_def]
  exact isStatement_imp α (isStatement_bot M)

/-- Syntactic verum `top` is a statement in any model `M`. -/
theorem isStatement_top (M : InfoModel P W) : M.IsStatement .top := by
  rw [IntFormula.top_def]
  exact isStatement_imp .bot (isStatement_bot M)

/-- **Proposition**: Every disjunction-free (`IsStandard`) formula is a
statement in any model `M`. -/
theorem isStatement_of_isStandard (M : InfoModel P W) {α : IntFormula P} (hα : α.IsStandard) :
    M.IsStatement α := by
  induction α with
  | var p => exact isStatement_var M p
  | bot => exact isStatement_bot M
  | or α β => exact ((IntFormula.isStandard_or α β).mp hα).elim
  | and α β ihα ihβ =>
    have h := (IntFormula.isStandard_and α β).mp hα
    exact isStatement_and (ihα h.1) (ihβ h.2)
  | imp α β _ ihβ =>
    have h := (IntFormula.isStandard_imp α β).mp hα
    exact isStatement_imp α (ihβ h.2)

end StatementClosure

end InfoModel

/-- Every disjunction-free (`IsStandard`) formula is an absolute statement. -/
theorem isAbsStatement_of_isStandard {P : Type u} {α : IntFormula P} (hα : α.IsStandard) :
    IsAbsStatement α :=
  fun _ M _ ↦ M.isStatement_of_isStandard hα

/-! ### Support, Inquisitiveness, and Informativeness (L1731–1736) -/

section SupportDecomposition

variable {P : Type u} {W : Type w}

/-- Epistemic decomposition of knowing how (L1735): `Kh α ↔ K α ∧ K □ (K α → Kh α)` is valid. -/
theorem valid_kh_biimp_k_and_k_box_k_imp_kh (α : IntFormula P) :
    ((DELKhFormula.kh α).biimp
      ((DELKhFormula.k (.ofIntFormula α)).and
        (.k (.box ((DELKhFormula.k (.ofIntFormula α)).imp (.kh α)))))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and]
  refine ⟨fun hkh ↦ ⟨?_, ?_⟩, fun ⟨hk, hbox⟩ ↦ ?_⟩
  · have himp := DELKhFormula.valid_univ (valid_kh_imp_k α) W M w hw
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp hkh
  · rw [DELKhFormula.satisfies_k]
    intro v _
    rw [DELKhFormula.satisfies_box]
    intro M' hsub _
    rw [DELKhFormula.satisfies_imp]
    intro _
    exact satisfies_kh_of_isSubmodel hsub hkh
  · rw [DELKhFormula.satisfies_k] at hbox
    have hbox_w := hbox w hw
    rw [DELKhFormula.satisfies_box] at hbox_w
    have himp := hbox_w M (InfoModel.IsSubmodel.refl M) hw
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp hk

namespace InfoModel

/-- Support equivalence with non-inquisitiveness and non-informativeness in the restricted
submodel `M.restrict s hs` (L1731–1736). -/
theorem supports_iff_not_isInquisitive_and_not_isInformative
    (M : InfoModel P W) (s : Set W) (hs : s.Nonempty) (hsM : s ⊆ M.worlds)
    (α : IntFormula P) :
    M.Supports s α ↔
      ¬ (M.restrict s hs).IsInquisitive α ∧ ¬ (M.restrict s hs).IsInformative α := by
  rw [supports_iff_validInModel_restrict_kh M s hs hsM α,
    ← isStatement_iff, ← isQuestion_iff,
    isStatement_iff_validInModel_k_box, isQuestion_iff_validInModel_k,
    DELKhFormula.validInModel_iff, DELKhFormula.validInModel_iff, DELKhFormula.validInModel_iff]
  refine ⟨fun h ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨hstmt, hq⟩ w hw ↦ ?_⟩
  · have hv := DELKhFormula.valid_univ (valid_kh_biimp_k_and_k_box_k_imp_kh α)
      W (M.restrict s hs) w hw
    rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and] at hv
    exact (hv.mp (h w hw)).2
  · have hv := DELKhFormula.valid_univ (valid_kh_biimp_k_and_k_box_k_imp_kh α)
      W (M.restrict s hs) w hw
    rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and] at hv
    exact (hv.mp (h w hw)).1
  · have hv := DELKhFormula.valid_univ (valid_kh_biimp_k_and_k_box_k_imp_kh α)
      W (M.restrict s hs) w hw
    rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and] at hv
    exact hv.mpr ⟨hq w hw, hstmt w hw⟩

/-- Support equivalence phrased via questions and statements in `M.restrict s hs`. -/
theorem supports_iff_isQuestion_and_isStatement
    (M : InfoModel P W) (s : Set W) (hs : s.Nonempty) (hsM : s ⊆ M.worlds)
    (α : IntFormula P) :
    M.Supports s α ↔
      (M.restrict s hs).IsQuestion α ∧ (M.restrict s hs).IsStatement α := by
  rw [supports_iff_not_isInquisitive_and_not_isInformative M s hs hsM α,
    isQuestion_iff, isStatement_iff, and_comm]

/-- **Proposition (Support, inquisitiveness, and informativeness, L1731–1733)**:
`M, s` supports `α` if `α` is neither inquisitive in `M_s` nor informative in `M_s`. -/
theorem supports_of_not_isInquisitive_of_not_isInformative
    {M : InfoModel P W} {s : Set W} (hs : s.Nonempty) (hsM : s ⊆ M.worlds)
    {α : IntFormula P} (hinq : ¬ (M.restrict s hs).IsInquisitive α)
    (hinfo : ¬ (M.restrict s hs).IsInformative α) : M.Supports s α :=
  (M.supports_iff_not_isInquisitive_and_not_isInformative s hs hsM α).mpr ⟨hinq, hinfo⟩

end InfoModel

end SupportDecomposition

/-! ### Concrete Intended-Domain Sanity Witnesses -/

section Witnesses

variable {P : Type u}

/-- On `twoWorldCountermodel p`, excluded middle `p ∨ ¬p` is inquisitive. -/
theorem isInquisitive_em_twoWorldCountermodel (p : P) :
    (twoWorldCountermodel p).IsInquisitive ((IntFormula.var p).or (IntFormula.var p).neg) := by
  rw [InfoModel.isInquisitive_iff_validInModel_kHat_dia, InfoModel.validInModel_kHat_dia_iff]
  refine ⟨twoWorldCountermodel p, InfoModel.IsSubmodel.refl _, .up true, trivial, ?_⟩
  rw [DELKhFormula.satisfies_and, DELKhFormula.satisfies_neg]
  exact ⟨validInModel_k_em_twoWorldCountermodel p (.up true) trivial,
    not_satisfies_kh_em_twoWorldCountermodel p (.up true)⟩

/-- On `twoWorldCountermodel p`, excluded middle `p ∨ ¬p` is a non-informative question. -/
theorem isQuestion_em_twoWorldCountermodel (p : P) :
    (twoWorldCountermodel p).IsQuestion ((IntFormula.var p).or (IntFormula.var p).neg) :=
  (InfoModel.isQuestion_iff_validInModel_k _ _).mpr (validInModel_k_em_twoWorldCountermodel p)

/-- On `twoWorldCountermodel p`, excluded middle `p ∨ ¬p` is not informative. -/
theorem not_isInformative_em_twoWorldCountermodel (p : P) :
    ¬ (twoWorldCountermodel p).IsInformative ((IntFormula.var p).or (IntFormula.var p).neg) :=
  InfoModel.isQuestion_iff.mp (isQuestion_em_twoWorldCountermodel p)

/-- On `twoWorldCountermodel p`, `¬¬p` is a statement. -/
theorem isStatement_neg_neg_var_twoWorldCountermodel (p : P) :
    (twoWorldCountermodel p).IsStatement (IntFormula.var p).neg.neg :=
  (twoWorldCountermodel p).isStatement_neg (IntFormula.var p).neg

/-- On `twoWorldCountermodel p`, `¬¬p` is informative. -/
theorem isInformative_neg_neg_var_twoWorldCountermodel (p : P) :
    (twoWorldCountermodel p).IsInformative (IntFormula.var p).neg.neg := by
  rw [InfoModel.isInformative_iff_validInModel_neg_k,
    InfoModel.validInModel_neg_k_iff_exists_not_satisfies]
  refine ⟨.up false, trivial, fun h ↦ ?_⟩
  rw [DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_neg,
    DELKhFormula.ofIntFormula_var, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_neg,
    DELKhFormula.satisfies_var, twoWorldCountermodel_val] at h
  exact h fun hp ↦ hp

/-- On `twoWorldCountermodel p`, `¬¬(p ∨ ¬p)` is a question (non-informative). -/
theorem isQuestion_neg_neg_em_twoWorldCountermodel (p : P) :
    (twoWorldCountermodel p).IsQuestion ((IntFormula.var p).or (IntFormula.var p).neg).neg.neg := by
  rw [InfoModel.isQuestion_iff_validInModel_k, InfoModel.validInModel_k_iff_forall_satisfies]
  intro w _
  rw [DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_neg,
    DELKhFormula.ofIntFormula_or, DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_var,
    DELKhFormula.satisfies_neg, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_or,
    DELKhFormula.satisfies_neg, DELKhFormula.satisfies_var]
  exact fun h ↦ h (Classical.em _)

/-- On `twoWorldCountermodel p`, `¬¬(p ∨ ¬p)` is not informative. -/
theorem not_isInformative_neg_neg_em_twoWorldCountermodel (p : P) :
    ¬ (twoWorldCountermodel p).IsInformative
        ((IntFormula.var p).or (IntFormula.var p).neg).neg.neg :=
  InfoModel.isQuestion_iff.mp (isQuestion_neg_neg_em_twoWorldCountermodel p)

/-- On `twoWorldCountermodel p`, `¬¬(p ∨ ¬p)` is also a statement. -/
theorem isStatement_neg_neg_em_twoWorldCountermodel (p : P) :
    (twoWorldCountermodel p).IsStatement ((IntFormula.var p).or (IntFormula.var p).neg).neg.neg :=
  (twoWorldCountermodel p).isStatement_neg _

/-- For distinct atoms `p ≠ q`, `p ∨ q` is inquisitive in `InfoModel.fullModel P`. -/
theorem isInquisitive_or_fullModel {p q : P} (hpq : p ≠ q) :
    (InfoModel.fullModel P).IsInquisitive ((IntFormula.var p).or (IntFormula.var q)) := by
  rw [InfoModel.isInquisitive_iff_validInModel_kHat_dia, InfoModel.validInModel_kHat_dia_iff]
  let s : Set (Set P) := {{p}, {q}}
  have hsne : s.Nonempty := ⟨{p}, Or.inl rfl⟩
  let M' : InfoModel P (Set P) := (InfoModel.fullModel P).restrict s hsne
  have hsub : M'.IsSubmodel (InfoModel.fullModel P) :=
    InfoModel.isSubmodel_restrict (by rw [InfoModel.fullModel_worlds]; exact Set.subset_univ _) hsne
  have hp_mem : ({p} : Set P) ∈ M'.worlds := by
    rw [InfoModel.restrict_worlds]
    exact Or.inl rfl
  refine ⟨M', hsub, {p}, hp_mem, ?_⟩
  rw [DELKhFormula.satisfies_and, DELKhFormula.satisfies_k, DELKhFormula.satisfies_neg]
  refine ⟨fun u hu ↦ ?_, fun hkh ↦ ?_⟩
  · rw [DELKhFormula.ofIntFormula_or, DELKhFormula.ofIntFormula_var, DELKhFormula.ofIntFormula_var,
      DELKhFormula.satisfies_or, DELKhFormula.satisfies_var, DELKhFormula.satisfies_var]
    rw [InfoModel.restrict_worlds] at hu
    rcases hu with rfl | rfl
    · left; rw [InfoModel.restrict_val, InfoModel.fullModel_val]; exact rfl
    · right; rw [InfoModel.restrict_val, InfoModel.fullModel_val]; exact rfl
  · have hsup := (satisfies_kh_iff_supports_worlds M' {p} _).mp hkh
    rw [InfoModel.supports_or, InfoModel.supports_var, InfoModel.supports_var] at hsup
    rcases hsup with hp | hq
    · have hpq' : p ∈ M'.val {q} := hp {q} (by rw [InfoModel.restrict_worlds]; exact Or.inr rfl)
      rw [InfoModel.restrict_val, InfoModel.fullModel_val, Set.mem_singleton_iff] at hpq'
      exact hpq hpq'
    · have hqp' : q ∈ M'.val {p} := hq {p} hp_mem
      rw [InfoModel.restrict_val, InfoModel.fullModel_val, Set.mem_singleton_iff] at hqp'
      exact hpq hqp'.symm

/-- For arbitrary atoms `p, q`, `p ∨ q` is informative in `InfoModel.fullModel P`. -/
theorem isInformative_or_fullModel (p q : P) :
    (InfoModel.fullModel P).IsInformative ((IntFormula.var p).or (IntFormula.var q)) := by
  rw [InfoModel.isInformative_iff_validInModel_neg_k,
    InfoModel.validInModel_neg_k_iff_exists_not_satisfies]
  refine ⟨∅, by rw [InfoModel.fullModel_worlds]; trivial, fun h ↦ ?_⟩
  rw [DELKhFormula.ofIntFormula_or, DELKhFormula.ofIntFormula_var, DELKhFormula.ofIntFormula_var,
    DELKhFormula.satisfies_or, DELKhFormula.satisfies_var, DELKhFormula.satisfies_var,
    InfoModel.fullModel_val] at h
  rcases h with hmem | hmem <;> exact hmem

/-- Concrete hybrid witness in `InfoModel.fullModel Bool`: `var true ∨ var false` is both
inquisitive and informative. -/
theorem isInquisitive_and_isInformative_or_fullModel_bool :
    (InfoModel.fullModel Bool).IsInquisitive ((IntFormula.var true).or (IntFormula.var false)) ∧
      (InfoModel.fullModel Bool).IsInformative ((IntFormula.var true).or (IntFormula.var false)) :=
  ⟨isInquisitive_or_fullModel (by decide), isInformative_or_fullModel true false⟩

/-- Absolute question witness: `p ∨ ¬p` is an absolute question, yet not an absolute statement. -/
theorem isAbsQuestion_and_not_isAbsStatement_em (p : P) :
    IsAbsQuestion ((IntFormula.var p).or (IntFormula.var p).neg) ∧
      ¬ IsAbsStatement ((IntFormula.var p).or (IntFormula.var p).neg) := by
  refine ⟨(isAbsQuestion_iff_taut _).mpr fun v ↦ ?_, fun h ↦ ?_⟩
  · rw [IntFormula.eval_or, IntFormula.eval_neg, IntFormula.eval_var]
    cases v p <;> decide
  · exact ((isAbsStatement_iff_forall_isStatement _).mp h (ULift.{u} Bool)
      (twoWorldCountermodel p)) (isInquisitive_em_twoWorldCountermodel p)

/-- Absolute statement witness: `var p` is an absolute statement, yet not an absolute question. -/
theorem isAbsStatement_and_not_isAbsQuestion_var (p : P) :
    IsAbsStatement (IntFormula.var p) ∧ ¬ IsAbsQuestion (IntFormula.var p) := by
  refine ⟨isAbsStatement_of_isStandard (IntFormula.isStandard_var p), fun h ↦ ?_⟩
  have hbot := (isAbsQuestion_iff_taut (.var p)).mp h (fun _ ↦ false)
  rw [IntFormula.eval_var] at hbot
  exact Bool.false_ne_true hbot

end Witnesses

end Papers.arxiv_2203_12253
