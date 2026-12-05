module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.DELKhCompleteness

/-!
# Modal Embeddings, Expressive Separation, Inquisitive Modal Logic, and Hyperintensionality
(`arXiv:2203.12253`, Sections 4 & 6)

Comparison of $\mathbf{InqB}$ and $\mathbf{DELKh}$ with standard modal logics $\mathbf{K}$,
$\mathbf{S5}$, and inquisitive modal logic ($\boxdot$, `InqModalFormula`):
- Modal translation `inqToModal` from `InqL` into `S5Proves` ($\mathbf{S5}$) and `KProves`
  ($\mathbf{K}$), with equivalence-closure countermodel preservation (L1897–1902).
- Equivalence of every propositional formula in `InqL` to a disjunction of statements
  `IntFormula.listOr α.dnfResolutions` (L1909–1915).
- Strict expressivity gap between inquisitive logic and the epistemic fragment $\mathbf{EL}$
  via `K̂ p` (L1921–1926).
- Inquisitive modal logic (`InqModalFormula`, `RelSupports`, `boxdot`, truth-conditionality) and
  the general relational three-way equivalence
  `M, R, {w} ⊩ ⊡ α ↔ M, R[w] ⊩ α ↔ M, w ⊨_R Kh α` (Section 6.2, L1951–2007).
- Hyperintensionality of `Kh` and failure of monotonic / extensional replacement inside `Kh`
  (L1392, L2007).

## Main declarations

- `Papers.arxiv_2203_12253.inqToModal`, `Papers.arxiv_2203_12253.eqvClosureRel`,
  `Papers.arxiv_2203_12253.not_satisfies_inqToModal_eqvClosureRel_of_not_satisfies`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_s5Proves_inqToModal`,
  `Papers.arxiv_2203_12253.s5Proves_inqToModal_iff_kProves_inqToModal`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_kProves_inqToModal`,
  `Papers.arxiv_2203_12253.mem_inqL_iff_s5Proves_and_kProves`.
- `Papers.arxiv_2203_12253.isAbsStatement_of_mem_dnfResolutions`,
  `Papers.arxiv_2203_12253.biimp_listOr_dnfResolutions_mem_inqL`.
- `Papers.arxiv_2203_12253.exists_isEpistemic_equiv_kh`,
  `Papers.arxiv_2203_12253.not_valid_kHat_var_biimp_kh`,
  `Papers.arxiv_2203_12253.exists_infoModel_kHat_var_ne_supports`.
- `Papers.arxiv_2203_12253.relSucc`, `Papers.arxiv_2203_12253.InqModalFormula`,
  `Papers.arxiv_2203_12253.RelSupports`, `Papers.arxiv_2203_12253.ofIntFormulaInqModal`,
  `Papers.arxiv_2203_12253.relSupports_singleton_boxdot`,
  `Papers.arxiv_2203_12253.relSupports_boxdot_iff_forall_singleton`,
  `Papers.arxiv_2203_12253.RelSatisfiesKh`,
  `Papers.arxiv_2203_12253.relSupports_univ_boxdot_equiv`,
  `Papers.arxiv_2203_12253.relSupports_boxdot_equiv_relSatisfiesKh`,
  `Papers.arxiv_2203_12253.relSatisfiesKh_univ_iff`.
- `Papers.arxiv_2203_12253.not_valid_kh_neg_neg_imp_kh_em`,
  `Papers.arxiv_2203_12253.not_valid_kh_em_biimp_kh_top`.

## Source correspondence

Corresponds to Section 4 (L1392) and Section 6 (, L1897–2007) of
`main.tex`:
- Modal translation to $\mathbf{S5}$ and $\mathbf{K}$ (L1897–1902):
  `inqToModal`, `mem_inqL_iff_s5Proves_and_kProves`.
- Equivalence to disjunction of statements in $\mathbf{InqB}$ (L1909–1915):
  `isAbsStatement_of_mem_dnfResolutions`, `biimp_listOr_dnfResolutions_mem_inqL`.
- Expressive weakness of $\mathbf{InqB}$ relative to $\mathbf{EL}$ (L1921–1926):
  `not_valid_kHat_var_biimp_kh`, `exists_infoModel_kHat_var_ne_supports`.
- Inquisitive modal logic and relational $\mathsf{Kh}$ (Section 6.2, L1951–2001):
  `InqModalFormula`, `RelSupports`, `RelSatisfiesKh`, `relSupports_univ_boxdot_equiv`,
  `relSupports_boxdot_equiv_relSatisfiesKh`.
- Hyperintensionality / non-replacement inside $\mathsf{Kh}$ (L1392, L2007):
  `not_valid_kh_neg_neg_imp_kh_em`, `not_valid_kh_em_biimp_kh_top`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Modal Translation into $\mathbf{S5}$ and $\mathbf{K}$ (Section 6.1, L1897–1926) -/

section ModalTranslationCorollaries

variable {P : Type u} {W : Type w}

/-- Modal translation `⋁_{ρ ∈ R(α)} □ ρ` of `α : IntFormula P` into `ModalFormula P`
(Section 6.1, L1898). -/
def inqToModal (α : IntFormula P) : ModalFormula P :=
  ModalFormula.disjList (α.dnfResolutions.map fun ρ ↦ (ofIntFormulaModal ρ).box)

lemma inqToModal_def (α : IntFormula P) :
    inqToModal α =
      ModalFormula.disjList (α.dnfResolutions.map fun ρ ↦ (ofIntFormulaModal ρ).box) := rfl

/-- Reflexive-symmetric-transitive closure of an accessibility relation `R : SetRel W W`. -/
def eqvClosureRel (R : SetRel W W) : SetRel W W :=
  {p : W × W | Relation.EqvGen (fun x y ↦ (x, y) ∈ R) p.1 p.2}

lemma mem_eqvClosureRel_iff {R : SetRel W W} {w v : W} :
    (w, v) ∈ eqvClosureRel R ↔ Relation.EqvGen (fun x y ↦ (x, y) ∈ R) w v := Iff.rfl

lemma subset_eqvClosureRel (R : SetRel W W) : R ⊆ eqvClosureRel R :=
  fun _ h ↦ Relation.EqvGen.rel _ _ h

lemma eqvClosureRel_isRefl (R : SetRel W W) : (eqvClosureRel R).IsRefl :=
  ⟨fun _ ↦ Relation.EqvGen.refl _⟩

lemma eqvClosureRel_isSymm (R : SetRel W W) : (eqvClosureRel R).IsSymm :=
  ⟨fun _ _ h ↦ Relation.EqvGen.symm _ _ h⟩

lemma eqvClosureRel_isTrans (R : SetRel W W) : (eqvClosureRel R).IsTrans :=
  ⟨fun _ _ _ h₁ h₂ ↦ Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Equivalence-closure countermodel preservation (L1901): if `(W, R, V), w ⊭ inqToModal α`,
then `(W, eqvClosureRel R, V), w ⊭ inqToModal α`. -/
theorem not_satisfies_inqToModal_eqvClosureRel_of_not_satisfies (R : SetRel W W)
    (V : P → Set W) (w : W) (α : IntFormula P)
    (h : ¬ (inqToModal α).Satisfies R V w) :
    ¬ (inqToModal α).Satisfies (eqvClosureRel R) V w := by
  rw [inqToModal_def, ModalFormula.satisfies_disjList] at h ⊢
  push Not at h ⊢
  intro ψ hψ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hψ
  have hρ' := h (ofIntFormulaModal ρ).box (List.mem_map_of_mem hρ)
  rw [ModalFormula.satisfies_box] at hρ' ⊢
  push Not at hρ' ⊢
  obtain ⟨v, hwv, hnv⟩ := hρ'
  refine ⟨v, subset_eqvClosureRel R hwv, fun hv ↦ hnv ?_⟩
  rw [satisfies_ofIntFormulaModal_iff_eval] at hv ⊢
  exact hv

/-- Equivalence-frame validity of `inqToModal α` coincides with arbitrary Kripke-frame validity
across any world universe `Type w` (L1901). -/
theorem validOnEquivFrames_inqToModal_iff_validOnAllFrames (α : IntFormula P) :
    (∀ (W : Type w) (R : SetRel W W) [R.IsRefl] [R.IsSymm] [R.IsTrans],
        (inqToModal α).ValidOnFrame R) ↔
      (∀ (W : Type w) (R : SetRel W W), (inqToModal α).ValidOnFrame R) := by
  refine ⟨fun h W R V w ↦ ?_, fun h W R _ _ _ ↦ h W R⟩
  by_contra hnot
  have heqv := not_satisfies_inqToModal_eqvClosureRel_of_not_satisfies R V w α hnot
  have : (eqvClosureRel R).IsRefl := eqvClosureRel_isRefl R
  have : (eqvClosureRel R).IsSymm := eqvClosureRel_isSymm R
  have : (eqvClosureRel R).IsTrans := eqvClosureRel_isTrans R
  exact heqv (h W (eqvClosureRel R) V w)

private lemma sdelkh_modalToDELKh_inqToModal_biimp (α : IntFormula P) :
    SDELKhProves ((modalToDELKh (inqToModal α)).biimp
      (.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ)))) := by
  rw [inqToModal_def, modalToDELKh_disjList, List.map_map]
  refine SDELKhProves.listOr_congr α.dnfResolutions fun ρ _ ↦ ?_
  rw [Function.comp_apply, modalToDELKh_box]
  exact SDELKhProves.k_congr (sdelkh_modalToDELKh_ofIntFormulaModal_biimp ρ)

private lemma s5Proves_s5Clause_bot_bot_biimp (l : List (IntFormula P)) :
    S5Proves (modalBiimp
      ({ prop := .bot, kHat := .bot, ks := l } : S5Clause P).toModal
      (ModalFormula.disjList (l.map fun γ ↦ (ofIntFormulaModal γ).box))) := by
  rw [S5Clause.toModal_def, ofIntFormulaModal_bot]
  have hdia : S5Proves (modalBiimp (ModalFormula.bot : ModalFormula P).dia .bot) := by
    have h1 := S5Proves.diaDef (.bot : ModalFormula P)
    have hbox : S5Proves (ModalFormula.bot : ModalFormula P).neg.box :=
      .nec (.taut fun v ↦ by simp)
    exact S5Proves.biimp_trans h1 (.mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_biimp, modalPropEval_neg, modalPropEval_bot,
        modalPropEval_box]
      cases v (ModalFormula.bot : ModalFormula P).neg.box <;> decide) hbox)
  have h1 := S5Proves.or_congr (S5Proves.biimp_refl (.bot : ModalFormula P))
    (S5Proves.or_congr hdia
      (S5Proves.biimp_refl (ModalFormula.disjList (l.map fun γ ↦ (ofIntFormulaModal γ).box))))
  exact S5Proves.biimp_trans h1 (.taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_bot]
    cases modalPropEval v (ModalFormula.disjList (l.map fun γ ↦ (ofIntFormulaModal γ).box)) <;>
      decide)

/-- In $\mathbf{S5}$, `inqToModal α` is provable if and only if some realization
`ρ ∈ α.dnfResolutions` is a classical propositional tautology. -/
theorem s5Proves_inqToModal_iff_exists_mem_dnfResolutions_taut (α : IntFormula P) :
    S5Proves (inqToModal α) ↔
      ∃ ρ ∈ α.dnfResolutions, ∀ v : PropAssignment P, ρ.eval v = true := by
  let c : S5Clause P := ⟨.bot, .bot, α.dnfResolutions⟩
  have hc := s5Proves_s5Clause_bot_bot_biimp α.dnfResolutions
  rw [← inqToModal_def] at hc
  have hs5 : S5Proves c.toModal ↔ S5Proves (inqToModal α) :=
    ⟨fun h ↦ .mp (S5Proves.biimp_mp hc) h, fun h ↦ .mp (S5Proves.biimp_mpr hc) h⟩
  rw [← hs5, s5Proves_s5Clause_iff_taut]
  refine ⟨fun h ↦ ?_, fun ⟨ρ, hρ, ht⟩ ↦ Or.inr ⟨ρ, hρ, fun v ↦ by
    rw [IntFormula.eval_or, ht v]; cases (IntFormula.bot : IntFormula P).eval v <;> decide⟩⟩
  rcases h with hbot | ⟨ρ, hρ, ht⟩
  · have hv := hbot (fun _ ↦ false)
    change IntFormula.eval (fun _ ↦ false) (IntFormula.bot.or IntFormula.bot) = true at hv
    simp at hv
  · refine ⟨ρ, hρ, fun v ↦ ?_⟩
    have hv := ht v
    change IntFormula.eval v (IntFormula.bot.or ρ) = true at hv
    rw [IntFormula.eval_or, IntFormula.eval_bot] at hv
    exact eq_true_of_bot_eq_true hv
where
  eq_true_of_bot_eq_true : ∀ {b : Bool}, (false ⊔ b = true) → b = true
    | true, _ => rfl
    | false, h => Bool.noConfusion h

/-- **Corollary (`InqL` to `S5L`, L1898)**: `α ∈ InqL P ↔ S5Proves (inqToModal α)`. -/
theorem mem_inqL_iff_s5Proves_inqToModal (α : IntFormula P) :
    α ∈ InqL P ↔ S5Proves (inqToModal α) := by
  rw [inqL_eq_inqKhL, mem_inqKhL_iff]
  have hvalid : (DELKhFormula.kh α).Valid ↔
      (DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).Valid := by
    have hbi := DELKhFormula.valid_iff.mp (valid_kh_biimp_listOr_k_dnfResolutions α)
    rw [DELKhFormula.valid_iff, DELKhFormula.valid_iff]
    refine ⟨fun h W M w hw ↦ ((DELKhFormula.satisfies_biimp _ _ _ _).mp (hbi W M w hw)).mp
        (h W M w hw),
      fun h W M w hw ↦ ((DELKhFormula.satisfies_biimp _ _ _ _).mp (hbi W M w hw)).mpr
        (h W M w hw)⟩
  rw [hvalid, ← sdelkhProves_iff_valid]
  have heqv := sdelkh_modalToDELKh_inqToModal_biimp α
  have hiff : SDELKhProves (modalToDELKh (inqToModal α)) ↔
      SDELKhProves (.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))) :=
    ⟨fun h ↦ .mp (SDELKhProves.biimp_mp heqv) h, fun h ↦ .mp (SDELKhProves.biimp_mpr heqv) h⟩
  rw [← hiff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.toSDELKh⟩
  refine (s5Proves_iff_forall_validInInfoModel.{u, u} (inqToModal α)).mpr fun W M u ↦ ?_
  have hsat := h.valid_univ W M u.1 u.2
  have heqv_sat := SDELKhProves.valid_univ heqv W M u.1 u.2
  rw [DELKhFormula.satisfies_biimp] at heqv_sat
  have hdisj := heqv_sat.mp hsat
  rw [DELKhFormula.satisfies_listOr] at hdisj
  obtain ⟨_, hmem, hk⟩ := hdisj
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hmem
  rw [inqToModal_def, ModalFormula.satisfies_disjList]
  refine ⟨(ofIntFormulaModal ρ).box, List.mem_map_of_mem hρ, ?_⟩
  rw [ModalFormula.satisfies_box]
  intro v _
  rw [satisfies_ofIntFormulaModal_iff_eval]
  rw [DELKhFormula.satisfies_k] at hk
  have hsat_v := hk v.1 v.2
  rw [DELKhFormula.satisfies_ofIntFormula_iff_eval] at hsat_v
  have hcongr := IntFormula.eval_congr (φ := ρ)
    (v₁ := M.toAssignment v.1)
    (v₂ := fun p ↦ @decide (v ∈ (fun p ↦ {u : M.worlds | p ∈ M.val u.1}) p)
      (Classical.propDecidable _))
    fun p _ ↦ Bool.eq_iff_iff.mpr <| by
      rw [InfoModel.toAssignment_eq_true_iff, @decide_eq_true_eq]
      rfl
  rwa [← hcongr]

/-- **Corollary (`S5L` to `KL` for `inqToModal α`, L1898)**:
`S5Proves (inqToModal α) ↔ KProves (inqToModal α)`. -/
theorem s5Proves_inqToModal_iff_kProves_inqToModal (α : IntFormula P) :
    S5Proves (inqToModal α) ↔ KProves (inqToModal α) := by
  refine ⟨fun h ↦ ?_, KProves.toS5Proves⟩
  obtain ⟨ρ, hρ, ht⟩ := (s5Proves_inqToModal_iff_exists_mem_dnfResolutions_taut α).mp h
  rw [inqToModal_def]
  exact KProves.of_mem_disjList (List.mem_map_of_mem hρ)
    (.nec (.taut ((modalIsTaut_ofIntFormulaModal_iff ρ).mpr ht)))

/-- **Corollary (`InqL` to `KL`, L1898)**: `α ∈ InqL P ↔ KProves (inqToModal α)`. -/
theorem mem_inqL_iff_kProves_inqToModal (α : IntFormula P) :
    α ∈ InqL P ↔ KProves (inqToModal α) :=
  (mem_inqL_iff_s5Proves_inqToModal α).trans (s5Proves_inqToModal_iff_kProves_inqToModal α)

/-- **Corollary (Section 6.1, L1897–1902)**: Complete equivalence linking `α ∈ InqL P`, syntactic
provability of `⋁_{ρ ∈ R(α)} □ρ` in $\mathbf{S5}$ and $\mathbf{K}$, and frame validity over all
frames and all equivalence frames in any world universe `Type w`. -/
theorem mem_inqL_iff_s5Proves_and_kProves (α : IntFormula P) :
    (α ∈ InqL P ↔ S5Proves (inqToModal α)) ∧
      (S5Proves (inqToModal α) ↔ KProves (inqToModal α)) ∧
      (KProves (inqToModal α) ↔
        ∀ (W : Type w) (R : SetRel W W), (inqToModal α).ValidOnFrame R) ∧
      ((∀ (W : Type w) (R : SetRel W W), (inqToModal α).ValidOnFrame R) ↔
        ∀ (W : Type w) (R : SetRel W W) [R.IsRefl] [R.IsSymm] [R.IsTrans],
          (inqToModal α).ValidOnFrame R) := by
  refine ⟨mem_inqL_iff_s5Proves_inqToModal α,
    s5Proves_inqToModal_iff_kProves_inqToModal α,
    ⟨fun h W R ↦ h.validOnFrame R, fun h ↦ ?_⟩,
    (validOnEquivFrames_inqToModal_iff_validOnAllFrames.{u, w} α).symm⟩
  refine (s5Proves_inqToModal_iff_kProves_inqToModal α).mp ?_
  refine (s5Proves_iff_forall_validOnEquivFrame.{u, w} (inqToModal α)).mpr ?_
  exact (validOnEquivFrames_inqToModal_iff_validOnAllFrames.{u, w} α).mpr h

/-- **Corollary (Section 6.1, L1909–1915)**: Every realization `ρ ∈ α.dnfResolutions` is an
absolute statement (`IsAbsStatement ρ`). -/
theorem isAbsStatement_of_mem_dnfResolutions (α : IntFormula P) {ρ : IntFormula P}
    (hρ : ρ ∈ α.dnfResolutions) : IsAbsStatement ρ :=
  isAbsStatement_of_isStandard (IntFormula.isStandard_of_mem_dnfResolutions hρ)

private lemma valid_listOr_k_biimp_kh_listOr (l : List (IntFormula P))
    (hl : ∀ ρ ∈ l, IsAbsStatement ρ) :
    ((DELKhFormula.listOr (l.map fun ρ ↦ .k (.ofIntFormula ρ))).biimp
      (.kh (IntFormula.listOr l))).Valid := by
  induction l with
  | nil =>
    rw [List.map_nil, DELKhFormula.listOr_nil, IntFormula.listOr_nil]
    exact DELKhFormula.valid_iff.mpr fun W M w hw ↦ by
      have hbot := DELKhFormula.valid_univ (valid_kh_bot_biimp_bot (P := P)) W M w hw
      rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_bot] at hbot ⊢
      exact hbot.symm
  | cons ρ rs ih =>
    cases rs with
    | nil =>
      rw [List.map_singleton, DELKhFormula.listOr_cons, DELKhFormula.listOr_nil,
        IntFormula.listOr_singleton]
      have hρ := (isAbsStatement_iff_valid_k_biimp_kh ρ).mp (hl ρ List.mem_cons_self)
      rw [DELKhFormula.valid_iff] at hρ ⊢
      intro W M w hw
      have hρw := hρ W M w hw
      rw [DELKhFormula.satisfies_biimp] at hρw ⊢
      rw [DELKhFormula.satisfies_or, DELKhFormula.satisfies_bot]
      exact ⟨fun h ↦ hρw.mp (h.elim id False.elim), fun h ↦ Or.inl (hρw.mpr h)⟩
    | cons σ ss =>
      rw [List.map_cons, DELKhFormula.listOr_cons, IntFormula.listOr_cons_cons]
      have htail := ih fun x hx ↦ hl x (List.mem_cons_of_mem ρ hx)
      have hρ := (isAbsStatement_iff_valid_k_biimp_kh ρ).mp (hl ρ List.mem_cons_self)
      have hor := valid_kh_or_biimp_kh_or_kh ρ (IntFormula.listOr (σ :: ss))
      rw [DELKhFormula.valid_iff] at htail hρ hor ⊢
      intro W M w hw
      have ht := (DELKhFormula.satisfies_biimp _ _ _ _).mp (htail W M w hw)
      have hp := (DELKhFormula.satisfies_biimp _ _ _ _).mp (hρ W M w hw)
      have ho := (DELKhFormula.satisfies_biimp _ _ _ _).mp (hor W M w hw)
      rw [DELKhFormula.satisfies_or] at ho
      rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_or]
      exact (or_congr hp ht).trans ho.symm

/-- **Corollary (Section 6.1, L1909–1915)**: Every propositional formula `α : IntFormula P` is
equivalent in `InqL P` to a disjunction of statements (`IntFormula.listOr α.dnfResolutions`). -/
theorem biimp_listOr_dnfResolutions_mem_inqL (α : IntFormula P) :
    (α.biimp (IntFormula.listOr α.dnfResolutions)) ∈ InqL P := by
  have h1 := valid_kh_biimp_listOr_k_dnfResolutions α
  have h2 := valid_listOr_k_biimp_kh_listOr α.dnfResolutions
    (fun _ hρ ↦ isAbsStatement_of_mem_dnfResolutions α hρ)
  have hkh : ((DELKhFormula.kh α).biimp (.kh (IntFormula.listOr α.dnfResolutions))).Valid := by
    rw [DELKhFormula.valid_iff] at h1 h2 ⊢
    intro W M w hw
    rw [DELKhFormula.satisfies_biimp]
    exact ((DELKhFormula.satisfies_biimp _ _ _ _).mp (h1 W M w hw)).trans
      ((DELKhFormula.satisfies_biimp _ _ _ _).mp (h2 W M w hw))
  have hfwd : (DELKhFormula.kh (α.imp (IntFormula.listOr α.dnfResolutions))).Valid := by
    rw [valid_kh_imp_iff_valid_kh_imp_kh, DELKhFormula.valid_iff]
    intro W M w hw
    exact ((DELKhFormula.satisfies_biimp _ _ _ _).mp
      (DELKhFormula.valid_iff.mp hkh W M w hw)).mp
  have hbwd : (DELKhFormula.kh ((IntFormula.listOr α.dnfResolutions).imp α)).Valid := by
    rw [valid_kh_imp_iff_valid_kh_imp_kh, DELKhFormula.valid_iff]
    intro W M w hw
    exact ((DELKhFormula.satisfies_biimp _ _ _ _).mp
      (DELKhFormula.valid_iff.mp hkh W M w hw)).mpr
  rw [inqL_eq_inqKhL, mem_inqKhL_iff, IntFormula.biimp_def]
  rw [DELKhFormula.valid_iff] at hfwd hbwd ⊢
  intro W M w hw
  rw [satisfies_kh_and_iff]
  exact ⟨hfwd W M w hw, hbwd W M w hw⟩

/-- Positive side of the expressivity comparison: every `Kh α` formula is valid-equivalent to an
epistemic ($\mathbf{EL}$) formula. -/
theorem exists_isEpistemic_equiv_kh (α : IntFormula P) :
    ∃ ψ : DELKhFormula P, ψ.IsEpistemic ∧ ((DELKhFormula.kh α).biimp ψ).Valid :=
  exists_isEpistemic_valid_biimp (.kh α)

/-- `K̂ p` belongs to the epistemic fragment $\mathbf{EL}$. -/
theorem isEpistemic_kHat_var (p : P) : (DELKhFormula.var p).kHat.IsEpistemic := by
  simp

/-- **Corollary (Section 6.1, L1921–1926)**: The epistemic formula `K̂ p` is not expressible by
any `Kh α` formula (`α : IntFormula P`) across `InfoModel`s, showing inquisitive logic is
strictly less expressive than $\mathbf{EL}$. -/
theorem not_valid_kHat_var_biimp_kh (p : P) (α : IntFormula P) :
    ¬ ((DELKhFormula.var p).kHat.biimp (.kh α)).Valid := by
  intro hval
  let M : InfoModel P (ULift.{u} Bool) := twoWorldCountermodel p
  have hM : (DELKhFormula.var p).kHat.Satisfies M (.up true) := by
    rw [DELKhFormula.satisfies_kHat]
    refine ⟨.up true, trivial, ?_⟩
    rw [DELKhFormula.satisfies_var, twoWorldCountermodel_val]
    simp
  have hsatM := DELKhFormula.valid_iff.mp hval (ULift.{u} Bool) M (.up true) trivial
  rw [DELKhFormula.satisfies_biimp] at hsatM
  have hkhM : (DELKhFormula.kh α).Satisfies M (.up true) := hsatM.mp hM
  have hne : ({ULift.up false} : Set (ULift.{u} Bool)).Nonempty := ⟨.up false, rfl⟩
  let M' : InfoModel P (ULift.{u} Bool) := M.restrict {.up false} hne
  have hsub : M'.IsSubmodel M := InfoModel.isSubmodel_restrict (Set.subset_univ _) hne
  have hkhM' : (DELKhFormula.kh α).Satisfies M' (.up false) :=
    satisfies_kh_of_isSubmodel hsub hkhM
  have hsatM' := DELKhFormula.valid_iff.mp hval (ULift.{u} Bool) M' (.up false) rfl
  rw [DELKhFormula.satisfies_biimp] at hsatM'
  have hkHatM' := hsatM'.mpr hkhM'
  rw [DELKhFormula.satisfies_kHat] at hkHatM'
  obtain ⟨v, hv, hvp⟩ := hkHatM'
  rw [InfoModel.restrict_worlds, Set.mem_singleton_iff] at hv
  subst hv
  rw [DELKhFormula.satisfies_var, InfoModel.restrict_val, twoWorldCountermodel_val] at hvp
  simp at hvp

/-- State-support formulation of the expressivity gap (L1921–1926): no `α : IntFormula P`
captures `M, w ⊨ K̂ p` via `M, M.worlds ⊩ α` across pointed models. -/
theorem exists_infoModel_kHat_var_ne_supports (p : P) (α : IntFormula P) :
    ∃ (M : InfoModel P (ULift.{u} Bool)) (w : ULift.{u} Bool),
      w ∈ M.worlds ∧ ¬ ((DELKhFormula.var p).kHat.Satisfies M w ↔ M.Supports M.worlds α) := by
  let M : InfoModel P (ULift.{u} Bool) := twoWorldCountermodel p
  have hne : ({ULift.up false} : Set (ULift.{u} Bool)).Nonempty := ⟨.up false, rfl⟩
  let M' : InfoModel P (ULift.{u} Bool) := M.restrict {.up false} hne
  by_cases h1 : (DELKhFormula.var p).kHat.Satisfies M (.up true) ↔ M.Supports M.worlds α
  · refine ⟨M', .up false, rfl, fun h2 ↦ ?_⟩
    have hM : (DELKhFormula.var p).kHat.Satisfies M (.up true) := by
      rw [DELKhFormula.satisfies_kHat]
      refine ⟨.up true, trivial, ?_⟩
      rw [DELKhFormula.satisfies_var, twoWorldCountermodel_val]
      simp
    have hkhM : (DELKhFormula.kh α).Satisfies M (.up true) :=
      (satisfies_kh_iff_supports_worlds M (.up true) α).mpr (h1.mp hM)
    have hkhM' : (DELKhFormula.kh α).Satisfies M' (.up false) :=
      satisfies_kh_of_isSubmodel (InfoModel.isSubmodel_restrict (Set.subset_univ _) hne) hkhM
    have hkHatM' := h2.mpr ((satisfies_kh_iff_supports_worlds M' (.up false) α).mp hkhM')
    rw [DELKhFormula.satisfies_kHat] at hkHatM'
    obtain ⟨v, hv, hvp⟩ := hkHatM'
    rw [InfoModel.restrict_worlds, Set.mem_singleton_iff] at hv
    subst hv
    rw [DELKhFormula.satisfies_var, InfoModel.restrict_val, twoWorldCountermodel_val] at hvp
    simp at hvp
  · exact ⟨M, .up true, trivial, h1⟩

end ModalTranslationCorollaries

/-! ### Comparison with Inquisitive Modal Logic (Section 6.2, L1951–2007) -/

section InquisitiveModalLogic

variable {P : Type u} {W : Type w}

/-- The relational successor state `R[w] = {v ∈ M.worlds | (w, v) ∈ R}` inside an
`InfoModel P W` equipped with a binary relation `R : SetRel W W` (Section 6.2, L1959). -/
def relSucc (M : InfoModel P W) (R : SetRel W W) (w : W) : Set W :=
  {v ∈ M.worlds | (w, v) ∈ R}

lemma relSucc_def (M : InfoModel P W) (R : SetRel W W) (w : W) :
    relSucc M R w = {v ∈ M.worlds | (w, v) ∈ R} := rfl

@[simp, grind =]
lemma mem_relSucc_iff {M : InfoModel P W} {R : SetRel W W} {w v : W} :
    v ∈ relSucc M R w ↔ v ∈ M.worlds ∧ (w, v) ∈ R := Iff.rfl

lemma relSucc_subset_worlds (M : InfoModel P W) (R : SetRel W W) (w : W) :
    relSucc M R w ⊆ M.worlds := fun _ hv ↦ hv.1

@[simp]
lemma relSucc_univ (M : InfoModel P W) (w : W) :
    relSucc M Set.univ w = M.worlds := by
  ext v
  simp

/-- Formulas of propositional inquisitive modal logic (Ciardelli 2016; Section 6.2, L1953)
with inquisitive disjunction `inqOr` (`⋎`) and inquisitive modality `boxdot` (`⊡`). -/
inductive InqModalFormula (P : Type u) : Type u where
  /-- Propositional variable `p : P`. -/
  | var (p : P) : InqModalFormula P
  /-- Falsum `⊥`. -/
  | bot : InqModalFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : InqModalFormula P) : InqModalFormula P
  /-- Inquisitive disjunction `φ ⋎ ψ`. -/
  | inqOr (φ ψ : InqModalFormula P) : InqModalFormula P
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : InqModalFormula P) : InqModalFormula P
  /-- Inquisitive modality `⊡ φ`. -/
  | boxdot (φ : InqModalFormula P) : InqModalFormula P
  deriving DecidableEq

namespace InqModalFormula

/-- Negation `¬ φ := φ → ⊥` in `InqModalFormula P`. -/
def neg (φ : InqModalFormula P) : InqModalFormula P :=
  φ.imp .bot

/-- Verum `⊤ := ⊥ → ⊥` in `InqModalFormula P`. -/
def top : InqModalFormula P :=
  (.bot : InqModalFormula P).imp .bot

/-- Classical disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` in `InqModalFormula P` (L1953). -/
def classOr (φ ψ : InqModalFormula P) : InqModalFormula P :=
  (φ.neg.and ψ.neg).neg

end InqModalFormula

/-- Support semantics `M, R, s ⊩ φ` for inquisitive modal logic on an information model `M`
equipped with accessibility relation `R : SetRel W W` (Definition 6.1.3 of Ciardelli 2016;
Section 6.2, L1954–1959). -/
def RelSupports (M : InfoModel P W) (R : SetRel W W) (s : Set W) : InqModalFormula P → Prop
  | .var p => ∀ w ∈ s, p ∈ M.val w
  | .bot => s = ∅
  | .and φ ψ => RelSupports M R s φ ∧ RelSupports M R s ψ
  | .inqOr φ ψ => RelSupports M R s φ ∨ RelSupports M R s ψ
  | .imp φ ψ => ∀ t ⊆ s, RelSupports M R t φ → RelSupports M R t ψ
  | .boxdot φ => ∀ w ∈ s, RelSupports M R (relSucc M R w) φ

@[simp, grind =]
lemma relSupports_var (M : InfoModel P W) (R : SetRel W W) (s : Set W) (p : P) :
    RelSupports M R s (.var p) ↔ ∀ w ∈ s, p ∈ M.val w := Iff.rfl

@[simp, grind =]
lemma relSupports_bot (M : InfoModel P W) (R : SetRel W W) (s : Set W) :
    RelSupports M R s .bot ↔ s = ∅ := Iff.rfl

@[simp, grind =]
lemma relSupports_and (M : InfoModel P W) (R : SetRel W W) (s : Set W)
    (φ ψ : InqModalFormula P) :
    RelSupports M R s (φ.and ψ) ↔ RelSupports M R s φ ∧ RelSupports M R s ψ := Iff.rfl

@[simp, grind =]
lemma relSupports_inqOr (M : InfoModel P W) (R : SetRel W W) (s : Set W)
    (φ ψ : InqModalFormula P) :
    RelSupports M R s (φ.inqOr ψ) ↔ RelSupports M R s φ ∨ RelSupports M R s ψ := Iff.rfl

@[simp, grind =]
lemma relSupports_imp (M : InfoModel P W) (R : SetRel W W) (s : Set W)
    (φ ψ : InqModalFormula P) :
    RelSupports M R s (φ.imp ψ) ↔
      ∀ t ⊆ s, RelSupports M R t φ → RelSupports M R t ψ := Iff.rfl

@[simp, grind =]
lemma relSupports_boxdot (M : InfoModel P W) (R : SetRel W W) (s : Set W)
    (φ : InqModalFormula P) :
    RelSupports M R s (.boxdot φ) ↔ ∀ w ∈ s, RelSupports M R (relSucc M R w) φ := Iff.rfl

/-- Downward persistence of inquisitive modal support `RelSupports`. -/
theorem RelSupports.anti {M : InfoModel P W} {R : SetRel W W} {φ : InqModalFormula P}
    {s t : Set W} (h : RelSupports M R t φ) (hst : s ⊆ t) : RelSupports M R s φ := by
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | inqOr _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | imp _ _ _ _ => exact fun r hrs hr ↦ h r (hrs.trans hst) hr
  | boxdot _ _ => exact fun w hw ↦ h w (hst hw)

/-- The empty state supports every `InqModalFormula P`. -/
@[simp]
theorem RelSupports.empty (M : InfoModel P W) (R : SetRel W W) (φ : InqModalFormula P) :
    RelSupports M R ∅ φ := by
  induction φ with
  | var _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | inqOr _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ ht _ ↦ (Set.subset_empty_iff.mp ht).symm ▸ ih₂
  | boxdot _ _ => simp

/-- **Singleton `boxdot` semantics (Section 6.2, L1960–1965)**:
`M, R, {w} ⊩ ⊡ φ ↔ M, R, R[w] ⊩ φ`. -/
theorem relSupports_singleton_boxdot (M : InfoModel P W) (R : SetRel W W) (w : W)
    (φ : InqModalFormula P) :
    RelSupports M R {w} (.boxdot φ) ↔ RelSupports M R (relSucc M R w) φ := by
  simp

/-- **Truth-conditionality of `boxdot` (Section 6.2, L1966)**:
`M, R, s ⊩ ⊡ φ` holds iff `M, R, {w} ⊩ ⊡ φ` for every world `w ∈ s`. -/
theorem relSupports_boxdot_iff_forall_singleton (M : InfoModel P W) (R : SetRel W W)
    (s : Set W) (φ : InqModalFormula P) :
    RelSupports M R s (.boxdot φ) ↔ ∀ w ∈ s, RelSupports M R {w} (.boxdot φ) := by
  simp

/-- Embedding of `IntFormula P` into the non-modal inquisitive fragment of `InqModalFormula P`. -/
def ofIntFormulaInqModal : IntFormula P → InqModalFormula P
  | .var p => .var p
  | .bot => .bot
  | .and α β => (ofIntFormulaInqModal α).and (ofIntFormulaInqModal β)
  | .or α β => (ofIntFormulaInqModal α).inqOr (ofIntFormulaInqModal β)
  | .imp α β => (ofIntFormulaInqModal α).imp (ofIntFormulaInqModal β)

@[simp, grind =]
lemma ofIntFormulaInqModal_var (p : P) :
    ofIntFormulaInqModal (.var p) = InqModalFormula.var p := rfl

@[simp, grind =]
lemma ofIntFormulaInqModal_bot :
    ofIntFormulaInqModal (.bot : IntFormula P) = InqModalFormula.bot := rfl

@[simp, grind =]
lemma ofIntFormulaInqModal_and (α β : IntFormula P) :
    ofIntFormulaInqModal (α.and β) =
      (ofIntFormulaInqModal α).and (ofIntFormulaInqModal β) := rfl

@[simp, grind =]
lemma ofIntFormulaInqModal_or (α β : IntFormula P) :
    ofIntFormulaInqModal (α.or β) =
      (ofIntFormulaInqModal α).inqOr (ofIntFormulaInqModal β) := rfl

@[simp, grind =]
lemma ofIntFormulaInqModal_imp (α β : IntFormula P) :
    ofIntFormulaInqModal (α.imp β) =
      (ofIntFormulaInqModal α).imp (ofIntFormulaInqModal β) := rfl

/-- On embedded `IntFormula P`, `RelSupports M R s (ofIntFormulaInqModal α)` coincides with
`M.Supports s α` independently of `R`. -/
@[simp, grind =]
theorem relSupports_ofIntFormulaInqModal_iff (M : InfoModel P W) (R : SetRel W W)
    (s : Set W) (α : IntFormula P) :
    RelSupports M R s (ofIntFormulaInqModal α) ↔ M.Supports s α := by
  induction α generalizing s with
  | var p => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp α β ih₁ ih₂ =>
    simp only [ofIntFormulaInqModal_imp, relSupports_imp, InfoModel.supports_imp]
    exact forall₂_congr fun t _ ↦ imp_congr (ih₁ t) (ih₂ t)

/-- Generalized relational knowing-how semantics `M, w ⊨_R Kh α` (Section 6.2, L1992):
`∃ x : ResSpace P α, ∀ v ∈ relSucc M R w, x ∈ M.actualRes v α`. -/
def RelSatisfiesKh (M : InfoModel P W) (R : SetRel W W) (w : W) (α : IntFormula P) : Prop :=
  ∃ x : ResSpace P α, ∀ v ∈ relSucc M R w, x ∈ M.actualRes v α

lemma relSatisfiesKh_def (M : InfoModel P W) (R : SetRel W W) (w : W) (α : IntFormula P) :
    RelSatisfiesKh M R w α =
      ∃ x : ResSpace P α, ∀ v ∈ relSucc M R w, x ∈ M.actualRes v α := rfl

@[simp, grind =]
lemma relSatisfiesKh_iff {M : InfoModel P W} {R : SetRel W W} {w : W} {α : IntFormula P} :
    RelSatisfiesKh M R w α ↔
      ∃ x : ResSpace P α, ∀ v ∈ relSucc M R w, x ∈ M.actualRes v α := Iff.rfl

/-- On the total relation `Set.univ`, `RelSatisfiesKh` coincides with `DELKhFormula.Satisfies`. -/
theorem relSatisfiesKh_univ_iff (M : InfoModel P W) (w : W) (α : IntFormula P) :
    RelSatisfiesKh M Set.univ w α ↔ (DELKhFormula.kh α).Satisfies M w := by
  simp [relSatisfiesKh_iff, Set.Nonempty, InfoModel.mem_modelRes_iff]

/-- **Total-relation equivalence (Section 6.2, L1974–1986)**: under the total relation
`Set.univ`, `M, Set.univ, M.worlds ⊩ ⊡ α`, `M, M.worlds ⊩ α`, `M, Set.univ, {w} ⊩ ⊡ α`,
and `M, w ⊨ Kh α` are all equivalent. -/
theorem relSupports_univ_boxdot_equiv (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (RelSupports M Set.univ M.worlds (.boxdot (ofIntFormulaInqModal α)) ↔
        M.Supports M.worlds α) ∧
      (M.Supports M.worlds α ↔
        RelSupports M Set.univ {w} (.boxdot (ofIntFormulaInqModal α))) ∧
      (RelSupports M Set.univ {w} (.boxdot (ofIntFormulaInqModal α)) ↔
        (DELKhFormula.kh α).Satisfies M w) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · rw [relSupports_singleton_boxdot, relSupports_ofIntFormulaInqModal_iff, relSucc_univ]
    exact (satisfies_kh_iff_supports_worlds M w α).symm

/-- **Arbitrary-relation three-way equivalence (Section 6.2, L1998)**: for every model `M`,
arbitrary binary relation `R : SetRel W W`, world `w : W`, and `α : IntFormula P`:
`M, R, {w} ⊩ ⊡ α ↔ M, R[w] ⊩ α ↔ M, w ⊨_R Kh α`. -/
theorem relSupports_boxdot_equiv_relSatisfiesKh (M : InfoModel P W) (R : SetRel W W) (w : W)
    (α : IntFormula P) :
    (RelSupports M R {w} (.boxdot (ofIntFormulaInqModal α)) ↔
        M.Supports (relSucc M R w) α) ∧
      (M.Supports (relSucc M R w) α ↔ RelSatisfiesKh M R w α) := by
  refine ⟨?_, ?_⟩
  · rw [relSupports_singleton_boxdot, relSupports_ofIntFormulaInqModal_iff]
  · rcases (relSucc M R w).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, relSatisfiesKh_iff, hemp]
      refine ⟨fun _ ↦ ⟨(instInhabitedResSpace α).default, fun _ hv ↦ hv.elim⟩,
        fun _ ↦ InfoModel.Supports.empty M α⟩
    · let M' : InfoModel P W := M.restrict (relSucc M R w) hne
      have hsup := supports_iff_validInModel_restrict_kh M (relSucc M R w) hne
        (relSucc_subset_worlds M R w) α
      rw [hsup, ← satisfies_kh_iff_validInModel hne.some_mem, DELKhFormula.satisfies_kh,
        relSatisfiesKh_iff]
      refine exists_congr fun x ↦ ?_
      rw [InfoModel.mem_modelRes_iff]
      refine forall₂_congr fun v hv ↦ ?_
      have heq : M'.val v = M.val v := rfl
      rw [actualRes_eq_of_val_eq heq α]

/-- Knowing-whether witness in inquisitive modal logic (L1954): in `twoWorldCountermodel p`,
`⊡ (p ⋎ ¬p)` fails under the total relation (`p` not settled), yet succeeds under the identity
relation `SetRel.id` (where every world knows its own value of `p`). -/
theorem boxdot_em_twoWorldCountermodel_witness (p : P) :
    ¬ RelSupports (twoWorldCountermodel p) Set.univ {.up true}
        (.boxdot (ofIntFormulaInqModal ((IntFormula.var p).or (IntFormula.var p).neg))) ∧
      RelSupports (twoWorldCountermodel p) SetRel.id {.up true}
        (.boxdot (ofIntFormulaInqModal ((IntFormula.var p).or (IntFormula.var p).neg))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hkh := (relSupports_univ_boxdot_equiv (twoWorldCountermodel p) (.up true)
      ((IntFormula.var p).or (IntFormula.var p).neg)).2.2.mp h
    exact not_satisfies_kh_em_twoWorldCountermodel p (.up true) hkh
  · rw [relSupports_singleton_boxdot, relSupports_ofIntFormulaInqModal_iff]
    have hsucc : relSucc (twoWorldCountermodel p) SetRel.id (.up true) = {.up true} := by
      ext v
      simp only [mem_relSucc_iff, SetRel.mem_id, twoWorldCountermodel_worlds, Set.mem_univ,
        true_and, Set.mem_singleton_iff, eq_comm]
    rw [hsucc, InfoModel.supports_or, InfoModel.supports_var]
    exact Or.inl fun v hv ↦ by
      rw [Set.mem_singleton_iff.mp hv, twoWorldCountermodel_val]
      simp

end InquisitiveModalLogic

/-! ### Hyperintensionality and Failure of Monotonic/Extensional Replacement (L1392, L2007) -/

section Hyperintensionality

variable {P : Type u}

/-- Classical double-negation elimination holds validly in `DELKhFormula` for any `α`. -/
theorem valid_ofIntFormula_neg_neg_imp_self (α : IntFormula P) :
    ((DELKhFormula.ofIntFormula α.neg.neg).imp (.ofIntFormula α)).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_imp, DELKhFormula.ofIntFormula_neg,
    DELKhFormula.ofIntFormula_neg, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_neg]
  exact Classical.not_not.mp

/-- **Non-monotonicity of `Kh` (Section 4, L1392)**: even though `⊨ ¬¬(p ∨ ¬p) → (p ∨ ¬p)`,
the know-how implication `Kh ¬¬(p ∨ ¬p) → Kh (p ∨ ¬p)` is invalid. -/
theorem not_valid_kh_neg_neg_imp_kh_em (p : P) :
    let α : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg
    ¬ ((DELKhFormula.kh α.neg.neg).imp (.kh α)).Valid := by
  intro α hval
  have hsat := DELKhFormula.valid_iff.mp hval (ULift.{u} Bool) (twoWorldCountermodel p)
    (.up true) trivial
  rw [DELKhFormula.satisfies_imp] at hsat
  have hnn : (DELKhFormula.kh α.neg.neg).Satisfies (twoWorldCountermodel p) (.up true) := by
    have hv := DELKhFormula.valid_univ (valid_kh_neg_neg_biimp_k α) (ULift.{u} Bool)
      (twoWorldCountermodel p) (.up true) trivial
    rw [DELKhFormula.satisfies_biimp] at hv
    exact hv.mpr (validInModel_k_em_twoWorldCountermodel p (.up true) trivial)
  exact not_satisfies_kh_em_twoWorldCountermodel p (.up true) (hsat hnn)

/-- Excluded middle `p ∨ ¬p` is classically equivalent to `⊤` across all information models. -/
theorem valid_ofIntFormula_em_biimp_top (p : P) :
    ((DELKhFormula.ofIntFormula ((IntFormula.var p).or (IntFormula.var p).neg)).biimp
      (.ofIntFormula .top)).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.ofIntFormula_or,
    DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_var, DELKhFormula.ofIntFormula_top,
    DELKhFormula.satisfies_or, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_top]
  exact ⟨fun _ ↦ trivial, fun _ ↦ Classical.em _⟩

/-- **Hyperintensionality of `Kh` (Section 6.2, L2007)**: although `⊨ (p ∨ ¬p) ↔ ⊤`,
`Kh (p ∨ ¬p) ↔ Kh ⊤` is invalid, demonstrating that replacement of classically equivalent
formulas fails inside `Kh`. -/
theorem not_valid_kh_em_biimp_kh_top (p : P) :
    ¬ ((DELKhFormula.kh ((IntFormula.var p).or (IntFormula.var p).neg)).biimp
      (.kh .top)).Valid := by
  intro hval
  have hsat := DELKhFormula.valid_iff.mp hval (ULift.{u} Bool) (twoWorldCountermodel p)
    (.up true) trivial
  rw [DELKhFormula.satisfies_biimp] at hsat
  have htop : (DELKhFormula.kh (.top : IntFormula P)).Satisfies
      (twoWorldCountermodel p) (.up true) := by
    rw [satisfies_kh_iff_supports_worlds]
    simp
  exact not_satisfies_kh_em_twoWorldCountermodel p (.up true) (hsat.mpr htop)

end Hyperintensionality

end Papers.arxiv_2203_12253
