module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.DELKhSyntax
public import Papers.arxiv_2203_12253.Resolutions

/-!
# Satisfaction Semantics, Entailment, and Validity in $\mathbf{DELKh}$ (`arXiv:2203.12253`)

Kripke-style satisfaction semantics (`DELKhFormula.Satisfies`), model validity (`ValidInModel`),
semantic entailment (`Entails`), validity (`Valid`), valuation quotient models
(`InfoModel.valModel`) with universe-polymorphic transfer (`entails_univ`, `valid_univ`), the
inquisitive knowing-how logic `InqKhL`, and concrete two-world model witnesses.

## Main declarations

- `Papers.arxiv_2203_12253.DELKhFormula.Satisfies`,
  `Papers.arxiv_2203_12253.DELKhFormula.satisfies_ofIntFormula_iff_eval`,
  `Papers.arxiv_2203_12253.DELKhFormula.satisfies_eq_of_eqOn`,
  `Papers.arxiv_2203_12253.DELKhFormula.satisfies_box_iff_forall_subset`.
- `Papers.arxiv_2203_12253.DELKhFormula.ValidInModel`,
  `Papers.arxiv_2203_12253.DELKhFormula.Entails`,
  `Papers.arxiv_2203_12253.DELKhFormula.Valid`, `Papers.arxiv_2203_12253.InqKhL`.
- `Papers.arxiv_2203_12253.InfoModel.valModel`,
  `Papers.arxiv_2203_12253.DELKhFormula.satisfies_iff_of_image_val_eq`,
  `Papers.arxiv_2203_12253.DELKhFormula.satisfies_valModel_iff`,
  `Papers.arxiv_2203_12253.DELKhFormula.entails_univ`,
  `Papers.arxiv_2203_12253.DELKhFormula.valid_univ`.
- `Papers.arxiv_2203_12253.twoWorldModel`,
  `Papers.arxiv_2203_12253.validInModel_k_em_twoWorldModel`,
  `Papers.arxiv_2203_12253.not_validInModel_kh_em_twoWorldModel`,
  `Papers.arxiv_2203_12253.satisfies_dia_kh_em_twoWorldModel`.

## Source correspondence

Corresponds to Section 3.2 (L816–840, L897) of `main.tex`:
- Semantics, model validity, entailment, and validity (L816–840):
  `DELKhFormula.Satisfies`, `DELKhFormula.ValidInModel`, `DELKhFormula.Entails`,
  `DELKhFormula.Valid`.
- Inquisitive knowing-how logic $\mathbf{InqKh}$ (L897): `InqKhL`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w w₁ w₂

/-! ### Semantics, Model Validity, Entailment, and Validity -/

namespace DELKhFormula

section Semantics

variable {P : Type u} {W : Type w}

/-- Satisfaction relation `M, w ⊨ φ` for $\mathbf{DELKh}$ on an information model `M` and world
`w : W` (Section 3.2). -/
def Satisfies (M : InfoModel P W) (w : W) : DELKhFormula P → Prop
  | .var p => p ∈ M.val w
  | .bot => False
  | .and φ ψ => φ.Satisfies M w ∧ ψ.Satisfies M w
  | .or φ ψ => φ.Satisfies M w ∨ ψ.Satisfies M w
  | .imp φ ψ => φ.Satisfies M w → ψ.Satisfies M w
  | .k φ => ∀ v ∈ M.worlds, φ.Satisfies M v
  | .kh α => (M.modelRes α).Nonempty
  | .box φ => ∀ M' : InfoModel P W, M'.IsSubmodel M → w ∈ M'.worlds → φ.Satisfies M' w

lemma satisfies_def (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    φ.Satisfies M w = match φ with
      | .var p => p ∈ M.val w
      | .bot => False
      | .and ψ χ => ψ.Satisfies M w ∧ χ.Satisfies M w
      | .or ψ χ => ψ.Satisfies M w ∨ χ.Satisfies M w
      | .imp ψ χ => ψ.Satisfies M w → χ.Satisfies M w
      | .k ψ => ∀ v ∈ M.worlds, ψ.Satisfies M v
      | .kh α => (M.modelRes α).Nonempty
      | .box ψ => ∀ M' : InfoModel P W, M'.IsSubmodel M → w ∈ M'.worlds → ψ.Satisfies M' w := by
  cases φ <;> rfl

@[simp, grind =]
lemma satisfies_var (M : InfoModel P W) (w : W) (p : P) :
    (var p).Satisfies M w ↔ p ∈ M.val w := Iff.rfl

@[simp, grind =]
lemma satisfies_bot (M : InfoModel P W) (w : W) :
    (bot : DELKhFormula P).Satisfies M w ↔ False := Iff.rfl

@[simp, grind =]
lemma satisfies_and (M : InfoModel P W) (w : W) (φ ψ : DELKhFormula P) :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := Iff.rfl

@[simp, grind =]
lemma satisfies_or (M : InfoModel P W) (w : W) (φ ψ : DELKhFormula P) :
    (φ.or ψ).Satisfies M w ↔ φ.Satisfies M w ∨ ψ.Satisfies M w := Iff.rfl

@[simp, grind =]
lemma satisfies_imp (M : InfoModel P W) (w : W) (φ ψ : DELKhFormula P) :
    (φ.imp ψ).Satisfies M w ↔ (φ.Satisfies M w → ψ.Satisfies M w) := Iff.rfl

@[simp, grind =]
lemma satisfies_k (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    (k φ).Satisfies M w ↔ ∀ v ∈ M.worlds, φ.Satisfies M v := Iff.rfl

@[simp, grind =]
lemma satisfies_kh (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (kh α).Satisfies M w ↔ (M.modelRes α).Nonempty := Iff.rfl

@[simp, grind =]
lemma satisfies_box (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    (box φ).Satisfies M w ↔
      ∀ M' : InfoModel P W, M'.IsSubmodel M → w ∈ M'.worlds → φ.Satisfies M' w := Iff.rfl

@[simp, grind =]
lemma satisfies_top (M : InfoModel P W) (w : W) :
    (top : DELKhFormula P).Satisfies M w ↔ True := by
  simp [top_def]

@[simp, grind =]
lemma satisfies_neg (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    φ.neg.Satisfies M w ↔ ¬ φ.Satisfies M w := by
  simp [neg_def]

@[simp, grind =]
lemma satisfies_biimp (M : InfoModel P W) (w : W) (φ ψ : DELKhFormula P) :
    (φ.biimp ψ).Satisfies M w ↔ (φ.Satisfies M w ↔ ψ.Satisfies M w) := by
  simp [biimp_def, iff_iff_implies_and_implies]

@[simp, grind =]
lemma satisfies_kHat (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    φ.kHat.Satisfies M w ↔ ∃ v ∈ M.worlds, φ.Satisfies M v := by
  simp [kHat_def]

@[simp, grind =]
lemma satisfies_khHat (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (khHat α).Satisfies M w ↔ M.modelRes α.neg = ∅ := by
  simp [khHat_def, Set.not_nonempty_iff_eq_empty]

@[simp, grind =]
lemma satisfies_dia (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    φ.dia.Satisfies M w ↔
      ∃ M' : InfoModel P W, M'.IsSubmodel M ∧ w ∈ M'.worlds ∧ φ.Satisfies M' w := by
  simp only [dia_def, satisfies_neg, satisfies_box, not_forall, not_not, exists_prop]

@[simp, grind =]
lemma satisfies_listOr (M : InfoModel P W) (w : W) (l : List (DELKhFormula P)) :
    (listOr l).Satisfies M w ↔ ∃ φ ∈ l, φ.Satisfies M w := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma satisfies_listAnd (M : InfoModel P W) (w : W) (l : List (DELKhFormula P)) :
    (listAnd l).Satisfies M w ↔ ∀ φ ∈ l, φ.Satisfies M w := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma satisfies_finOr (M : InfoModel P W) (w : W) {n : ℕ} (f : Fin n → DELKhFormula P) :
    (finOr f).Satisfies M w ↔ ∃ i : Fin n, (f i).Satisfies M w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [finOr_succ, satisfies_or, ih, Fin.exists_fin_succ]

@[simp, grind =]
lemma satisfies_finAnd (M : InfoModel P W) (w : W) {n : ℕ} (f : Fin n → DELKhFormula P) :
    (finAnd f).Satisfies M w ↔ ∀ i : Fin n, (f i).Satisfies M w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [finAnd_succ, satisfies_and, ih, Fin.forall_fin_succ]

/-- Satisfaction of an embedded propositional formula `ofIntFormula α` coincides with classical
Boolean evaluation under `M.toAssignment w`. -/
@[simp, grind =]
theorem satisfies_ofIntFormula_iff_eval (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (ofIntFormula α).Satisfies M w ↔ α.eval (M.toAssignment w) = true := by
  induction α with
  | var p => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp ψ χ ihψ ihχ =>
    rw [ofIntFormula_imp, satisfies_imp, ihψ, ihχ, IntFormula.eval_imp]
    cases ψ.eval (M.toAssignment w) <;> cases χ.eval (M.toAssignment w) <;> decide

/-- Satisfaction depends only on the world set and the restriction of the valuation to `worlds`:
if `M₁` and `M₂` have the same `worlds` and agree on `val` for every `v ∈ M₁.worlds`, then they
satisfy the same `DELKhFormula`s at every `w ∈ M₁.worlds`. -/
theorem satisfies_eq_of_eqOn {M₁ M₂ : InfoModel P W} (hw : M₁.worlds = M₂.worlds)
    (hv : ∀ v ∈ M₁.worlds, M₁.val v = M₂.val v) {w : W} (hwm : w ∈ M₁.worlds)
    (φ : DELKhFormula P) : φ.Satisfies M₁ w ↔ φ.Satisfies M₂ w := by
  induction φ generalizing M₁ M₂ w with
  | var p => simp [hv w hwm]
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hw hv hwm) (ih₂ hw hv hwm)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hw hv hwm) (ih₂ hw hv hwm)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hw hv hwm) (ih₂ hw hv hwm)
  | k _ ih =>
    simp only [satisfies_k]
    refine ⟨fun h v hv2 ↦ ?_, fun h v hv1 ↦ ?_⟩
    · have hv1 : v ∈ M₁.worlds := hw.symm ▸ hv2
      exact (ih hw hv hv1).mp (h v hv1)
    · exact (ih hw hv hv1).mpr (h v (hw ▸ hv1))
  | kh α =>
    simp only [satisfies_kh, Set.Nonempty, InfoModel.mem_modelRes_iff]
    refine exists_congr fun x ↦ ⟨fun h v hv2 ↦ ?_, fun h v hv1 ↦ ?_⟩
    · have hv1 : v ∈ M₁.worlds := hw.symm ▸ hv2
      rw [← actualRes_eq_of_val_eq (hv v hv1) α]
      exact h v hv1
    · rw [actualRes_eq_of_val_eq (hv v hv1) α]
      exact h v (hw ▸ hv1)
  | box _ ih =>
    simp only [satisfies_box]
    refine ⟨fun h M' hsub hw' ↦ ?_, fun h M' hsub hw' ↦ ?_⟩
    · have hsub1 : M'.IsSubmodel M₁ :=
        ⟨hw.symm ▸ hsub.1, fun v hv' ↦ (hsub.2 v hv').trans (hv v (hw.symm ▸ hsub.1 hv')).symm⟩
      exact h M' hsub1 hw'
    · have hsub2 : M'.IsSubmodel M₂ :=
        ⟨hw ▸ hsub.1, fun v hv' ↦ (hsub.2 v hv').trans (hv v (hsub.1 hv'))⟩
      exact h M' hsub2 hw'

/-- `□ φ` holds at `(M, w)` if and only if `φ` holds at `(M.restrict s _, w)` for every subset
`s ⊆ M.worlds` containing `w`. -/
theorem satisfies_box_iff_forall_subset {M : InfoModel P W} {w : W} (φ : DELKhFormula P) :
    (box φ).Satisfies M w ↔
      ∀ s ⊆ M.worlds, ∀ hw' : w ∈ s, φ.Satisfies (M.restrict s ⟨w, hw'⟩) w := by
  refine ⟨fun h s hs hw' ↦
      h (M.restrict s ⟨w, hw'⟩) (InfoModel.isSubmodel_restrict hs ⟨w, hw'⟩) hw',
    fun h M' hsub hw' ↦ ?_⟩
  have hres := h M'.worlds hsub.1 hw'
  exact (satisfies_eq_of_eqOn (M₁ := M.restrict M'.worlds ⟨w, hw'⟩) (M₂ := M')
    rfl (fun v hv ↦ (hsub.2 v hv).symm) hw' φ).mp hres

/-- Model validity `M ⊨ φ`: `φ` holds at every world `w ∈ M.worlds`. -/
def ValidInModel (M : InfoModel P W) (φ : DELKhFormula P) : Prop :=
  ∀ w ∈ M.worlds, φ.Satisfies M w

lemma validInModel_def (M : InfoModel P W) (φ : DELKhFormula P) :
    φ.ValidInModel M = ∀ w ∈ M.worlds, φ.Satisfies M w := rfl

@[simp, grind =]
lemma validInModel_iff {M : InfoModel P W} {φ : DELKhFormula P} :
    φ.ValidInModel M ↔ ∀ w ∈ M.worlds, φ.Satisfies M w := Iff.rfl

/-- Semantic entailment `Γ ⊨ φ` in $\mathbf{DELKh}$ over pointed information models with world type
in `Type u`. -/
def Entails (Γ : Set (DELKhFormula P)) (φ : DELKhFormula P) : Prop :=
  ∀ (W : Type u) (M : InfoModel P W) (w : W),
    w ∈ M.worlds → (∀ γ ∈ Γ, γ.Satisfies M w) → φ.Satisfies M w

lemma entails_def (Γ : Set (DELKhFormula P)) (φ : DELKhFormula P) :
    Entails Γ φ = ∀ (W : Type u) (M : InfoModel P W) (w : W),
      w ∈ M.worlds → (∀ γ ∈ Γ, γ.Satisfies M w) → φ.Satisfies M w := rfl

@[simp, grind =]
lemma entails_iff {Γ : Set (DELKhFormula P)} {φ : DELKhFormula P} :
    Entails Γ φ ↔ ∀ (W : Type u) (M : InfoModel P W) (w : W),
      w ∈ M.worlds → (∀ γ ∈ Γ, γ.Satisfies M w) → φ.Satisfies M w := Iff.rfl

/-- Semantic validity `⊨ φ` in $\mathbf{DELKh}$, defined as `Entails ∅ φ`. -/
def Valid (φ : DELKhFormula P) : Prop :=
  Entails ∅ φ

lemma valid_def (φ : DELKhFormula P) : φ.Valid = Entails ∅ φ := rfl

@[simp, grind =]
lemma valid_iff {φ : DELKhFormula P} :
    φ.Valid ↔ ∀ (W : Type u) (M : InfoModel P W) (w : W), w ∈ M.worlds → φ.Satisfies M w := by
  simp [valid_def]

end Semantics

end DELKhFormula

/-! ### Valuation Quotient Model and Universe-Polymorphic Validity -/

namespace InfoModel

section ValModel

variable {P : Type u} {W : Type w}

/-- The valuation quotient model of `M : InfoModel P W` on `Set P`, with world set
`M.val '' M.worlds` and valuation `id`. Its world carrier lives in `Type u` regardless of `W`. -/
def valModel (M : InfoModel P W) : InfoModel P (Set P) where
  worlds := M.val '' M.worlds
  nonempty :=
    let ⟨w, hw⟩ := M.nonempty
    ⟨M.val w, Set.mem_image_of_mem M.val hw⟩
  val := id

@[simp, grind =]
lemma valModel_worlds (M : InfoModel P W) :
    M.valModel.worlds = M.val '' M.worlds := rfl

@[simp, grind =]
lemma valModel_val (M : InfoModel P W) (S : Set P) :
    M.valModel.val S = S := rfl

end ValModel

end InfoModel

namespace DELKhFormula

section UniverseTransfer

variable {P : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Satisfaction is invariant under valuation-image equivalence: if two models have the same set of
realized valuations `M₁.val '' M₁.worlds = M₂.val '' M₂.worlds` and `M₁.val w₁ = M₂.val w₂` for
`w₁ ∈ M₁.worlds`, `w₂ ∈ M₂.worlds`, then they satisfy the exact same `DELKhFormula`s. -/
theorem satisfies_iff_of_image_val_eq {M₁ : InfoModel P W₁} {M₂ : InfoModel P W₂}
    (himg : M₁.val '' M₁.worlds = M₂.val '' M₂.worlds)
    {w₁ : W₁} {w₂ : W₂} (hw₁ : w₁ ∈ M₁.worlds) (hw₂ : w₂ ∈ M₂.worlds)
    (hval : M₁.val w₁ = M₂.val w₂) (φ : DELKhFormula P) :
    φ.Satisfies M₁ w₁ ↔ φ.Satisfies M₂ w₂ := by
  induction φ generalizing M₁ M₂ w₁ w₂ with
  | var p => simp [hval]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ himg hw₁ hw₂ hval) (ih₂ himg hw₁ hw₂ hval)
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ himg hw₁ hw₂ hval) (ih₂ himg hw₁ hw₂ hval)
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ himg hw₁ hw₂ hval) (ih₂ himg hw₁ hw₂ hval)
  | k ψ ih =>
    simp only [satisfies_k]
    refine ⟨fun h v₂ hv₂ ↦ ?_, fun h v₁ hv₁ ↦ ?_⟩
    · have hmem : M₂.val v₂ ∈ M₁.val '' M₁.worlds := himg ▸ Set.mem_image_of_mem M₂.val hv₂
      obtain ⟨v₁, hv₁, hv_eq⟩ := hmem
      exact (ih himg hv₁ hv₂ hv_eq).mp (h v₁ hv₁)
    · have hmem : M₁.val v₁ ∈ M₂.val '' M₂.worlds := himg.symm ▸ Set.mem_image_of_mem M₁.val hv₁
      obtain ⟨v₂, hv₂, hv_eq⟩ := hmem
      exact (ih himg hv₁ hv₂ hv_eq.symm).mpr (h v₂ hv₂)
  | kh α =>
    simp only [satisfies_kh, Set.Nonempty, InfoModel.mem_modelRes_iff]
    refine exists_congr fun x ↦ ⟨fun h v₂ hv₂ ↦ ?_, fun h v₁ hv₁ ↦ ?_⟩
    · have hmem : M₂.val v₂ ∈ M₁.val '' M₁.worlds := himg ▸ Set.mem_image_of_mem M₂.val hv₂
      obtain ⟨v₁, hv₁, hv_eq⟩ := hmem
      rw [← actualRes_eq_of_val_eq hv_eq α]
      exact h v₁ hv₁
    · have hmem : M₁.val v₁ ∈ M₂.val '' M₂.worlds := himg.symm ▸ Set.mem_image_of_mem M₁.val hv₁
      obtain ⟨v₂, hv₂, hv_eq⟩ := hmem
      rw [← actualRes_eq_of_val_eq hv_eq α]
      exact h v₂ hv₂
  | box ψ ih =>
    rw [satisfies_box_iff_forall_subset, satisfies_box_iff_forall_subset]
    refine ⟨fun h s₂ hs₂ hw₂' ↦ ?_, fun h s₁ hs₁ hw₁' ↦ ?_⟩
    · let s₁ : Set W₁ := {v₁ ∈ M₁.worlds | M₁.val v₁ ∈ M₂.val '' s₂}
      have hs₁ : s₁ ⊆ M₁.worlds := fun _ hv ↦ hv.1
      have hw₁' : w₁ ∈ s₁ := ⟨hw₁, hval ▸ Set.mem_image_of_mem M₂.val hw₂'⟩
      have himg' : (M₁.restrict s₁ ⟨w₁, hw₁'⟩).val '' (M₁.restrict s₁ ⟨w₁, hw₁'⟩).worlds =
          (M₂.restrict s₂ ⟨w₂, hw₂'⟩).val '' (M₂.restrict s₂ ⟨w₂, hw₂'⟩).worlds := by
        ext S
        simp only [InfoModel.restrict_worlds, InfoModel.restrict_val, Set.mem_image, s₁,
          Set.mem_ofPred_eq]
        refine ⟨fun ⟨v₁, ⟨_, ⟨v₂, hv₂, hv_eq⟩⟩, hS⟩ ↦ ⟨v₂, hv₂, hv_eq.trans hS⟩,
          fun ⟨v₂, hv₂, hS⟩ ↦ ?_⟩
        have hmem : M₂.val v₂ ∈ M₁.val '' M₁.worlds :=
          himg ▸ Set.mem_image_of_mem M₂.val (hs₂ hv₂)
        obtain ⟨v₁, hv₁, hv_eq⟩ := hmem
        exact ⟨v₁, ⟨hv₁, ⟨v₂, hv₂, hv_eq.symm⟩⟩, hv_eq.trans hS⟩
      exact (ih himg' hw₁' hw₂' hval).mp (h s₁ hs₁ hw₁')
    · let s₂ : Set W₂ := {v₂ ∈ M₂.worlds | M₂.val v₂ ∈ M₁.val '' s₁}
      have hs₂ : s₂ ⊆ M₂.worlds := fun _ hv ↦ hv.1
      have hw₂' : w₂ ∈ s₂ := ⟨hw₂, hval.symm ▸ Set.mem_image_of_mem M₁.val hw₁'⟩
      have himg' : (M₁.restrict s₁ ⟨w₁, hw₁'⟩).val '' (M₁.restrict s₁ ⟨w₁, hw₁'⟩).worlds =
          (M₂.restrict s₂ ⟨w₂, hw₂'⟩).val '' (M₂.restrict s₂ ⟨w₂, hw₂'⟩).worlds := by
        ext S
        simp only [InfoModel.restrict_worlds, InfoModel.restrict_val, Set.mem_image, s₂,
          Set.mem_ofPred_eq]
        refine ⟨fun ⟨v₁, hv₁, hS⟩ ↦ ?_,
          fun ⟨v₂, ⟨_, ⟨v₁, hv₁, hv_eq⟩⟩, hS⟩ ↦ ⟨v₁, hv₁, hv_eq.trans hS⟩⟩
        have hmem : M₁.val v₁ ∈ M₂.val '' M₂.worlds :=
          himg.symm ▸ Set.mem_image_of_mem M₁.val (hs₁ hv₁)
        obtain ⟨v₂, hv₂, hv_eq⟩ := hmem
        exact ⟨v₂, ⟨hv₂, ⟨v₁, hv₁, hv_eq.symm⟩⟩, hv_eq.trans hS⟩
      exact (ih himg' hw₁' hw₂' hval).mpr (h s₂ hs₂ hw₂')

/-- Every pointed model `(M, w)` with `w ∈ M.worlds` satisfies the exact same `DELKhFormula`s as
its `Type u`-carried valuation quotient `(M.valModel, M.val w)`. -/
theorem satisfies_valModel_iff {M : InfoModel P W} {w : W} (hw : w ∈ M.worlds)
    (φ : DELKhFormula P) : φ.Satisfies M.valModel (M.val w) ↔ φ.Satisfies M w := by
  have himg : M.valModel.val '' M.valModel.worlds = M.val '' M.worlds := by
    simp [InfoModel.valModel]
  exact satisfies_iff_of_image_val_eq himg (Set.mem_image_of_mem M.val hw) hw rfl φ

/-- Universe-polymorphic form of `DELKhFormula.Entails`: entailment over `Type u` models transfers
to every information model over any world universe `Type w`. -/
theorem entails_univ {Γ : Set (DELKhFormula P)} {φ : DELKhFormula P} (h : Entails Γ φ)
    (W : Type w) (M : InfoModel P W) (w : W) (hw : w ∈ M.worlds)
    (hΓ : ∀ γ ∈ Γ, γ.Satisfies M w) : φ.Satisfies M w := by
  rw [← satisfies_valModel_iff hw]
  exact h (Set P) M.valModel (M.val w) (Set.mem_image_of_mem M.val hw)
    fun γ hγ ↦ (satisfies_valModel_iff hw γ).mpr (hΓ γ hγ)

/-- Universe-polymorphic form of `DELKhFormula.Valid`: validity over `Type u` models transfers to
every information model over any world universe `Type w`. -/
theorem valid_univ {φ : DELKhFormula P} (h : φ.Valid) (W : Type w) (M : InfoModel P W)
    (w : W) (hw : w ∈ M.worlds) : φ.Satisfies M w :=
  entails_univ h W M w hw fun _ hγ ↦ hγ.elim

end UniverseTransfer

end DELKhFormula

/-- The inquisitive knowing-how logic
$\mathbf{InqKh} = \{\alpha \in \mathbf{PL} \mid \models \mathsf{Kh}\alpha\}$
(Section 3.2, L897). -/
def InqKhL (P : Type u) : Set (IntFormula P) :=
  {α : IntFormula P | (DELKhFormula.kh α).Valid}

lemma inqKhL_def (P : Type u) :
    InqKhL P = {α : IntFormula P | (DELKhFormula.kh α).Valid} := rfl

@[simp, grind =]
lemma mem_inqKhL_iff {P : Type u} {α : IntFormula P} :
    α ∈ InqKhL P ↔ (DELKhFormula.kh α).Valid := Iff.rfl

/-! ### Concrete Intended-Domain Sanity Witnesses -/

section Witnesses

/-- Concrete 2-world information model over `Bool` atoms where atom `true` holds at world `true`
and atom `false` holds at world `false`. -/
def twoWorldModel : InfoModel Bool Bool where
  worlds := Set.univ
  nonempty := ⟨true, trivial⟩
  val w := {w}

@[simp]
lemma twoWorldModel_worlds : twoWorldModel.worlds = Set.univ := rfl

@[simp]
lemma twoWorldModel_val (w : Bool) : twoWorldModel.val w = {w} := rfl

/-- Positive witness for `actualRes`: at world `true`, `true` is an actual resolution of `var true`.
-/
theorem mem_actualRes_twoWorldModel_true :
    (⟨true, rfl⟩ : ResSpace Bool (.var true)) ∈ twoWorldModel.actualRes true (.var true) :=
  Set.mem_singleton true

/-- Negative witness for `actualRes`: at world `false`, `var true` has no actual resolutions. -/
theorem actualRes_twoWorldModel_false_eq_empty :
    twoWorldModel.actualRes false (.var true) = ∅ := by
  ext x
  simp [InfoModel.mem_actualRes_var]

/-- Positive `Satisfies` and `ValidInModel` witness: `K (var true ∨ ¬ var true)` is valid in
`twoWorldModel`. -/
theorem validInModel_k_em_twoWorldModel :
    (DELKhFormula.k
      ((DELKhFormula.var true).or (DELKhFormula.var true).neg)).ValidInModel twoWorldModel := by
  intro _ _ v _
  by_cases hv : true ∈ twoWorldModel.val v
  · exact Or.inl hv
  · exact Or.inr hv

/-- Negative `Satisfies` witness: `Kh (var true ∨ ¬ var true)` fails at world `true` in
`twoWorldModel` because no single potential resolution works at both worlds `true` and `false`. -/
theorem not_satisfies_kh_em_twoWorldModel :
    ¬ (DELKhFormula.kh ((IntFormula.var true).or (IntFormula.var true).neg)).Satisfies
        twoWorldModel true := by
  intro ⟨x, hx⟩
  have ht :
      x ∈ twoWorldModel.actualRes true ((IntFormula.var true).or (IntFormula.var true).neg) :=
    (InfoModel.mem_modelRes_iff twoWorldModel _ x).mp hx true trivial
  have hf :
      x ∈ twoWorldModel.actualRes false ((IntFormula.var true).or (IntFormula.var true).neg) :=
    (InfoModel.mem_modelRes_iff twoWorldModel _ x).mp hx false trivial
  rcases (InfoModel.mem_actualRes_or twoWorldModel true _ _ x).mp ht with
    ⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩
  · rcases (InfoModel.mem_actualRes_or twoWorldModel false _ _ (Sum.inl a)).mp hf with
      ⟨a', ha', _⟩ | ⟨_, _, hcon⟩
    · simp at ha'
    · cases hcon
  · have hne : (twoWorldModel.actualRes true (.var true)).Nonempty :=
      ⟨⟨true, rfl⟩, mem_actualRes_twoWorldModel_true⟩
    rw [actualRes_neg_of_nonempty twoWorldModel true (.var true) hne] at hb
    exact hb

/-- Negative `ValidInModel` witness: `Kh (var true ∨ ¬ var true)` is not valid in `twoWorldModel`.
-/
theorem not_validInModel_kh_em_twoWorldModel :
    ¬ (DELKhFormula.kh ((IntFormula.var true).or (IntFormula.var true).neg)).ValidInModel
        twoWorldModel :=
  fun h ↦ not_satisfies_kh_em_twoWorldModel (h true trivial)

/-- Positive dynamic-update witness: `◇ (Kh (var true ∨ ¬ var true))` holds at world `true` in
`twoWorldModel` via restriction to `{true}`. -/
theorem satisfies_dia_kh_em_twoWorldModel :
    (DELKhFormula.kh ((IntFormula.var true).or (IntFormula.var true).neg)).dia.Satisfies
      twoWorldModel true := by
  rw [DELKhFormula.satisfies_dia]
  have hmem : true ∈ ({true} : Set Bool) := Set.mem_singleton true
  have hne : ({true} : Set Bool).Nonempty := ⟨true, hmem⟩
  let M' : InfoModel Bool Bool := twoWorldModel.restrict {true} hne
  refine ⟨M', InfoModel.isSubmodel_restrict (Set.subset_univ _) hne, hmem, ?_⟩
  refine ⟨(Sum.inl ⟨true, rfl⟩ : ResSpace Bool ((IntFormula.var true).or _)), ?_⟩
  refine (InfoModel.mem_modelRes_iff M' _ _).mpr fun v hv ↦ ?_
  have hveq : v = true := Set.mem_singleton_iff.mp hv
  subst hveq
  exact Or.inl ⟨⟨true, rfl⟩, Set.mem_singleton true, rfl⟩

end Witnesses

end Papers.arxiv_2203_12253
