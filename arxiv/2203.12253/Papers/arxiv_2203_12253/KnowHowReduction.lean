module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.DELKhSemantics

/-!
# Know-How Introspection, Resolvability, and Reduction Validities (Section 3.2)

World-independence and introspection of $\mathsf{Kh}$ and $\mathsf{K}$,
resolvability-equals-truth equivalence, the de re / de dicto comparison
between $\mathsf{Kh}$ and $\mathsf{K}$, failure of
uniform substitution, negative translation,
syntactic reduction validities for $\mathsf{Kh}$, and the alternative
submodel characterization of implication together with a formal
counterexample refuting the literal unprimed wording of L1004.

## Main declarations

- Propositional list conjunction: `Papers.arxiv_2203_12253.intListAnd`,
  `Papers.arxiv_2203_12253.supports_intListAnd_iff`,
  `Papers.arxiv_2203_12253.ofIntFormula_intListAnd`,
  `Papers.arxiv_2203_12253.satisfies_ofIntFormula_intListAnd_iff`.
- Introspection & resolvability: `Papers.arxiv_2203_12253.satisfies_kh_iff_validInModel`,
  `Papers.arxiv_2203_12253.satisfies_neg_kh_iff_validInModel`,
  `Papers.arxiv_2203_12253.satisfies_k_iff_validInModel`,
  `Papers.arxiv_2203_12253.satisfies_neg_k_iff_validInModel`,
  `Papers.arxiv_2203_12253.valid_kh_biimp_k_kh`,
  `Papers.arxiv_2203_12253.valid_neg_kh_biimp_k_neg_kh`,
  `Papers.arxiv_2203_12253.resOfSet_nonempty_iff_eval`,
  `Papers.arxiv_2203_12253.satisfies_ofIntFormula_iff_nonempty_actualRes`,
  `Papers.arxiv_2203_12253.satisfies_ofIntFormula_neg_iff_actualRes_eq_empty`.
- De re / de dicto & uniform substitution counterexample:
  `Papers.arxiv_2203_12253.valid_kh_imp_k`, `Papers.arxiv_2203_12253.valid_kh_var_biimp_k_var`,
  `Papers.arxiv_2203_12253.twoWorldCountermodel`,
  `Papers.arxiv_2203_12253.not_valid_k_em_imp_kh_em`,
  `Papers.arxiv_2203_12253.not_valid_kh_em_biimp_k_em`,
  `Papers.arxiv_2203_12253.not_closed_subst_inqKhL`.
- Negative translation & reduction laws:
  `Papers.arxiv_2203_12253.valid_kh_neg_biimp_k_neg`,
  `Papers.arxiv_2203_12253.valid_kh_neg_neg_biimp_k`,
  `Papers.arxiv_2203_12253.valid_kh_bot_biimp_bot`,
  `Papers.arxiv_2203_12253.valid_kh_or_biimp_kh_or_kh`,
  `Papers.arxiv_2203_12253.valid_kh_and_biimp_kh_and_kh`,
  `Papers.arxiv_2203_12253.valid_kh_imp_biimp_k_box_imp`,
  `Papers.arxiv_2203_12253.satisfies_kh_imp_iff_forall_isSubmodel`,
  `Papers.arxiv_2203_12253.not_satisfies_kh_imp_biimp_forall_unprimed`.

## Source correspondence

Corresponds to Section 3.2 of `main.tex` (L861–1010):
- World-independence and introspection (, L862–871):
  `satisfies_kh_iff_validInModel`, `satisfies_neg_kh_iff_validInModel`,
  `satisfies_k_iff_validInModel`, `satisfies_neg_k_iff_validInModel`,
  `valid_kh_biimp_k_kh`, `valid_neg_kh_biimp_k_neg_kh`.
- Resolvability equals truth (, L900–903, L915):
  `resOfSet_nonempty_iff_eval`, `satisfies_ofIntFormula_iff_nonempty_actualRes`,
  `satisfies_ofIntFormula_neg_iff_actualRes_eq_empty`.
- `Kh` stronger than `K` (, L930–932): `valid_kh_imp_k`.
- Atomic coincidence (, L934–936): `valid_kh_var_biimp_k_var`.
- Excluded-middle & uniform-substitution counterexample (, L939–945):
  `twoWorldCountermodel`, `not_valid_k_em_imp_kh_em`, `not_valid_kh_em_biimp_k_em`,
  `not_closed_subst_inqKhL`.
- Negative translation (, L948–950):
  `valid_kh_neg_biimp_k_neg`, `valid_kh_neg_neg_biimp_k`.
- Know-how reduction validities (, L958–969):
  `valid_kh_bot_biimp_bot`, `valid_kh_or_biimp_kh_or_kh`,
  `valid_kh_and_biimp_kh_and_kh`, `valid_kh_imp_biimp_k_box_imp`.
- Alternative implication semantics (, L1003–1005):
  `satisfies_kh_imp_iff_forall_isSubmodel` (repaired primed form),
  `not_satisfies_kh_imp_biimp_forall_unprimed` (literal unprimed counterexample).

## Formalization Notes

- Missing-prime typographical discrepancy in Proposition  (L1004,
  and proof/L1017): the text writes `for any M' ⊆ M, M ⊨ Kh α implies M ⊨ Kh β` instead of
  `M' ⊨ Kh α implies M' ⊨ Kh β`. The intended primed statement is proved in
  `satisfies_kh_imp_iff_forall_isSubmodel`, and the literal unprimed reading is refuted on
  `twoWorldCountermodel` by `not_satisfies_kh_imp_biimp_forall_unprimed`.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### List Conjunction Helper for Propositional Formulas -/

section IntListAnd

variable {P : Type u} {W : Type w}

/-- Finite right-associated conjunction of a list of propositional formulas `IntFormula P`,
sending `[]` to `IntFormula.top`. -/
def intListAnd : List (IntFormula P) → IntFormula P
  | [] => .top
  | a :: l => a.and (intListAnd l)

@[simp, grind =]
lemma intListAnd_nil : intListAnd ([] : List (IntFormula P)) = .top := rfl

@[simp, grind =]
lemma intListAnd_cons (a : IntFormula P) (l : List (IntFormula P)) :
    intListAnd (a :: l) = a.and (intListAnd l) := rfl

lemma intListAnd_append (l₁ l₂ : List (IntFormula P)) :
    intListAnd (l₁ ++ l₂) = l₁.foldr IntFormula.and (intListAnd l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp, grind =]
theorem supports_intListAnd_iff (M : InfoModel P W) (s : Set W) (l : List (IntFormula P)) :
    M.Supports s (intListAnd l) ↔ ∀ α ∈ l, M.Supports s α := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
theorem ofIntFormula_intListAnd (l : List (IntFormula P)) :
    DELKhFormula.ofIntFormula (intListAnd l) =
      DELKhFormula.listAnd (l.map DELKhFormula.ofIntFormula) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Satisfaction of `DELKhFormula.ofIntFormula (intListAnd l)` holds iff every member of `l` is
satisfied under `DELKhFormula.ofIntFormula`. -/
theorem satisfies_ofIntFormula_intListAnd_iff (M : InfoModel P W) (w : W)
    (l : List (IntFormula P)) :
    (DELKhFormula.ofIntFormula (intListAnd l)).Satisfies M w ↔
      ∀ α ∈ l, (DELKhFormula.ofIntFormula α).Satisfies M w := by
  rw [ofIntFormula_intListAnd, DELKhFormula.satisfies_listAnd]
  simp

end IntListAnd

/-! ### World-Independence, Introspection, and Resolvability -/

section IntrospectionAndResolvability

variable {P : Type u} {W : Type w}

/-- World invariance of `Kh α`: satisfaction at `w` equals satisfaction at `v`. -/
lemma satisfies_kh_iff_satisfies_kh (M : InfoModel P W) (w v : W) (α : IntFormula P) :
    (DELKhFormula.kh α).Satisfies M w ↔ (DELKhFormula.kh α).Satisfies M v := by
  rw [DELKhFormula.satisfies_kh, DELKhFormula.satisfies_kh]

private lemma bool_sup_eq_true_iff (a b : Bool) : a ⊔ b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_inf_eq_true_iff (a b : Bool) : a ⊓ b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_himp_eq_true_iff (a b : Bool) :
    a ⇨ b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- **Proposition (, `Kh` world-independence)**: At any `w ∈ M.worlds`,
`M, w ⊨ Kh α` iff `M ⊨ Kh α`. -/
theorem satisfies_kh_iff_validInModel {M : InfoModel P W} {w : W} (hw : w ∈ M.worlds)
    (α : IntFormula P) :
    (DELKhFormula.kh α).Satisfies M w ↔ (DELKhFormula.kh α).ValidInModel M := by
  rw [DELKhFormula.validInModel_iff]
  exact ⟨fun h v _ ↦ (satisfies_kh_iff_satisfies_kh M w v α).mp h, fun h ↦ h w hw⟩

/-- **Proposition (, `¬Kh` world-independence)**: At any `w ∈ M.worlds`,
`M, w ⊨ ¬ Kh α` iff `M ⊨ ¬ Kh α`. -/
theorem satisfies_neg_kh_iff_validInModel {M : InfoModel P W} {w : W} (hw : w ∈ M.worlds)
    (α : IntFormula P) :
    (DELKhFormula.kh α).neg.Satisfies M w ↔ (DELKhFormula.kh α).neg.ValidInModel M := by
  rw [DELKhFormula.validInModel_iff, DELKhFormula.satisfies_neg]
  refine ⟨fun h v _ ↦ ?_, fun h hkh ↦ ?_⟩
  · rw [DELKhFormula.satisfies_neg]
    exact fun hkh ↦ h ((satisfies_kh_iff_satisfies_kh M v w α).mp hkh)
  · have h' := h w hw
    rw [DELKhFormula.satisfies_neg] at h'
    exact h' hkh

/-- **Proposition (, `K` world-independence)**: At any `w ∈ M.worlds`,
`M, w ⊨ K φ` iff `M ⊨ K φ`. -/
theorem satisfies_k_iff_validInModel {M : InfoModel P W} {w : W} (hw : w ∈ M.worlds)
    (φ : DELKhFormula P) :
    (DELKhFormula.k φ).Satisfies M w ↔ (DELKhFormula.k φ).ValidInModel M := by
  rw [DELKhFormula.validInModel_iff]
  refine ⟨fun h v _ ↦ ?_, fun h ↦ h w hw⟩
  rw [DELKhFormula.satisfies_k] at h ⊢
  exact h

/-- **Proposition (, `¬K` world-independence)**: At any `w ∈ M.worlds`,
`M, w ⊨ ¬ K φ` iff `M ⊨ ¬ K φ`. -/
theorem satisfies_neg_k_iff_validInModel {M : InfoModel P W} {w : W} (hw : w ∈ M.worlds)
    (φ : DELKhFormula P) :
    (DELKhFormula.k φ).neg.Satisfies M w ↔ (DELKhFormula.k φ).neg.ValidInModel M := by
  rw [DELKhFormula.validInModel_iff, DELKhFormula.satisfies_neg]
  refine ⟨fun h v hv ↦ ?_, fun h hk ↦ ?_⟩
  · rw [DELKhFormula.satisfies_neg]
    exact fun hkv ↦
      h ((satisfies_k_iff_validInModel hw φ).mpr ((satisfies_k_iff_validInModel hv φ).mp hkv))
  · have h' := h w hw
    rw [DELKhFormula.satisfies_neg] at h'
    exact h' hk

/-- **Proposition (, positive introspection)**: `Kh α ↔ K Kh α` is valid. -/
theorem valid_kh_biimp_k_kh (α : IntFormula P) :
    ((DELKhFormula.kh α).biimp (.k (.kh α))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_k]
  exact ⟨fun h v _ ↦ (satisfies_kh_iff_satisfies_kh M w v α).mp h, fun h ↦ h w hw⟩

/-- **Proposition (, negative introspection)**: `¬ Kh α ↔ K ¬ Kh α` is valid.
-/
theorem valid_neg_kh_biimp_k_neg_kh (α : IntFormula P) :
    ((DELKhFormula.kh α).neg.biimp (.k (DELKhFormula.kh α).neg)).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_k, DELKhFormula.satisfies_neg]
  refine ⟨fun h v _ ↦ ?_, fun h ↦ ?_⟩
  · rw [DELKhFormula.satisfies_neg]
    exact fun hkh ↦ h ((satisfies_kh_iff_satisfies_kh M v w α).mp hkh)
  · have h' := h w hw
    rw [DELKhFormula.satisfies_neg] at h'
    exact h'

/-- Nonemptiness of the actual resolution set `resOfSet S α` coincides with classical Boolean
evaluation `α.eval v = true` for any `v : PropAssignment P` agreeing with membership in `S`. -/
theorem resOfSet_nonempty_iff_eval {S : Set P} {v : PropAssignment P}
    (hv : ∀ p, v p = true ↔ p ∈ S) (α : IntFormula P) :
    (resOfSet S α).Nonempty ↔ α.eval v = true := by
  classical
  induction α with
  | var p =>
    rw [IntFormula.eval_var, hv p]
    refine ⟨fun ⟨x, hx⟩ ↦ (mem_resOfSet_var S p x).mp hx, fun hp ↦ ?_⟩
    exact ⟨default, (mem_resOfSet_var S p default).mpr hp⟩
  | bot =>
    simp [resOfSet_bot]
  | or α β ihα ihβ =>
    rw [IntFormula.eval_or, bool_sup_eq_true_iff, ← ihα, ← ihβ]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (mem_resOfSet_or S α β x).mp hx with ⟨a, ha, _⟩ | ⟨b, hb, _⟩
      · exact Or.inl ⟨a, ha⟩
      · exact Or.inr ⟨b, hb⟩
    · rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨Sum.inl a, (mem_resOfSet_or S α β (Sum.inl a)).mpr (Or.inl ⟨a, ha, rfl⟩)⟩
      · exact ⟨Sum.inr b, (mem_resOfSet_or S α β (Sum.inr b)).mpr (Or.inr ⟨b, hb, rfl⟩)⟩
  | and α β ihα ihβ =>
    rw [IntFormula.eval_and, bool_inf_eq_true_iff, ← ihα, ← ihβ]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_⟩
    · have hmem := (mem_resOfSet_and S α β x).mp hx
      exact ⟨⟨x.1, hmem.1⟩, ⟨x.2, hmem.2⟩⟩
    · exact ⟨(a, b), (mem_resOfSet_and S α β (a, b)).mpr ⟨ha, hb⟩⟩
  | imp α β ihα ihβ =>
    rw [IntFormula.eval_imp, bool_himp_eq_true_iff, ← ihα, ← ihβ]
    refine ⟨fun ⟨f, hf⟩ ⟨x, hx⟩ ↦ ⟨f x, (mem_resOfSet_imp S α β f).mp hf x hx⟩, fun h ↦ ?_⟩
    by_cases hα : (resOfSet S α).Nonempty
    · obtain ⟨y, hy⟩ := h hα
      exact ⟨fun _ ↦ y, (mem_resOfSet_imp S α β (fun _ ↦ y)).mpr fun _ _ ↦ hy⟩
    · refine ⟨fun _ ↦ default, (mem_resOfSet_imp S α β _).mpr fun x hx ↦ ?_⟩
      exact absurd ⟨x, hx⟩ hα

/-- **Proposition**: Classical satisfaction of `α` at `(M, w)` coincides
with nonemptiness of `M.actualRes w α`. -/
theorem satisfies_ofIntFormula_iff_nonempty_actualRes (M : InfoModel P W) (w : W)
    (α : IntFormula P) :
    (DELKhFormula.ofIntFormula α).Satisfies M w ↔ (M.actualRes w α).Nonempty := by
  rw [DELKhFormula.satisfies_ofIntFormula_iff_eval, InfoModel.actualRes_def]
  exact (resOfSet_nonempty_iff_eval (InfoModel.toAssignment_eq_true_iff M w) α).symm

/-- **Proposition (, negation)**: `M, w ⊨ ¬ α` if and only if
`M.actualRes w α = ∅`. -/
theorem satisfies_ofIntFormula_neg_iff_actualRes_eq_empty (M : InfoModel P W) (w : W)
    (α : IntFormula P) :
    (DELKhFormula.ofIntFormula α.neg).Satisfies M w ↔ M.actualRes w α = ∅ := by
  rw [DELKhFormula.ofIntFormula_neg, DELKhFormula.satisfies_neg,
    satisfies_ofIntFormula_iff_nonempty_actualRes, Set.not_nonempty_iff_eq_empty]

end IntrospectionAndResolvability

/-! ### `Kh` vs `K`, Uniform-Substitution Counterexample, and Negative Translation -/

section KhVsKAndCounterexample

variable {P : Type u} {W : Type w}

/-- **Proposition**: `Kh α → K α` is valid for every `α : IntFormula P`.
-/
theorem valid_kh_imp_k (α : IntFormula P) :
    ((DELKhFormula.kh α).imp (.k (.ofIntFormula α))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_k]
  intro ⟨x, hx⟩ v hv
  rw [satisfies_ofIntFormula_iff_nonempty_actualRes]
  exact ⟨x, (InfoModel.mem_modelRes_iff M α x).mp hx v hv⟩

/-- **Proposition**: `Kh p ↔ K p` is valid for every atomic variable `p`.
-/
theorem valid_kh_var_biimp_k_var (p : P) :
    ((DELKhFormula.kh (.var p)).biimp (.k (.var p))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_k]
  refine ⟨fun ⟨x, hx⟩ v hv ↦ ?_, fun h ↦ ⟨default, ?_⟩⟩
  · rw [DELKhFormula.satisfies_var]
    exact (InfoModel.mem_actualRes_var M v p x).mp
      ((InfoModel.mem_modelRes_iff M (.var p) x).mp hx v hv)
  · refine (InfoModel.mem_modelRes_iff M (.var p) default).mpr fun v hv ↦ ?_
    rw [InfoModel.mem_actualRes_var]
    have hv' := h v hv
    rwa [DELKhFormula.satisfies_var] at hv'

/-- Two-world countermodel on `ULift.{u} Bool` for , mapping `.up true ↦ {p}`
and `.up false ↦ ∅`. -/
def twoWorldCountermodel (p : P) : InfoModel P (ULift.{u} Bool) where
  worlds := Set.univ
  nonempty := ⟨.up true, trivial⟩
  val w := if w.down then {p} else ∅

@[simp]
lemma twoWorldCountermodel_worlds (p : P) :
    (twoWorldCountermodel p).worlds = Set.univ := rfl

@[simp]
lemma twoWorldCountermodel_val (p : P) (w : ULift.{u} Bool) :
    (twoWorldCountermodel p).val w = if w.down then {p} else ∅ := rfl

/-- `K (p ∨ ¬p)` is valid in `twoWorldCountermodel p`. -/
theorem validInModel_k_em_twoWorldCountermodel (p : P) :
    (DELKhFormula.k (.ofIntFormula ((IntFormula.var p).or (IntFormula.var p).neg))).ValidInModel
      (twoWorldCountermodel p) := by
  intro _ _ v _
  rw [DELKhFormula.ofIntFormula_or, DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_var,
    DELKhFormula.satisfies_or, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_var]
  cases hv : v.down <;> simp [hv]

/-- `Kh (p ∨ ¬p)` fails at every world `w` in `twoWorldCountermodel p`. -/
theorem not_satisfies_kh_em_twoWorldCountermodel (p : P) (w : ULift.{u} Bool) :
    ¬ (DELKhFormula.kh ((IntFormula.var p).or (IntFormula.var p).neg)).Satisfies
        (twoWorldCountermodel p) w := by
  rw [DELKhFormula.satisfies_kh]
  rintro ⟨x, hx⟩
  have ht := (InfoModel.mem_modelRes_iff (twoWorldCountermodel p) _ x).mp hx (.up true) trivial
  have hf := (InfoModel.mem_modelRes_iff (twoWorldCountermodel p) _ x).mp hx (.up false) trivial
  rcases (InfoModel.mem_actualRes_or (twoWorldCountermodel p) (.up true) _ _ x).mp ht with
    ⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩
  · rcases (InfoModel.mem_actualRes_or (twoWorldCountermodel p) (.up false) _ _
        (Sum.inl a)).mp hf with ⟨a', ha', _⟩ | ⟨_, _, hcon⟩
    · rw [InfoModel.mem_actualRes_var] at ha'
      simp at ha'
    · cases hcon
  · have hne : ((twoWorldCountermodel p).actualRes (.up true) (.var p)).Nonempty :=
      ⟨default, (InfoModel.mem_actualRes_var _ _ _ _).mpr (by simp)⟩
    rw [actualRes_neg_of_nonempty (twoWorldCountermodel p) (.up true) (.var p) hne] at hb
    exact hb

/-- **Example**: `K (p ∨ ¬p) → Kh (p ∨ ¬p)` is not valid. -/
theorem not_valid_k_em_imp_kh_em (p : P) :
    ¬ ((DELKhFormula.k (.ofIntFormula ((IntFormula.var p).or (IntFormula.var p).neg))).imp
        (.kh ((IntFormula.var p).or (IntFormula.var p).neg))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro h
  have hsat := h (ULift.{u} Bool) (twoWorldCountermodel p) (.up true) trivial
  rw [DELKhFormula.satisfies_imp] at hsat
  exact not_satisfies_kh_em_twoWorldCountermodel p (.up true)
    (hsat (validInModel_k_em_twoWorldCountermodel p (.up true) trivial))

/-- **Example**: `Kh (p ∨ ¬p) ↔ K (p ∨ ¬p)` is not valid. -/
theorem not_valid_kh_em_biimp_k_em (p : P) :
    ¬ ((DELKhFormula.kh ((IntFormula.var p).or (IntFormula.var p).neg)).biimp
        (.k (.ofIntFormula ((IntFormula.var p).or (IntFormula.var p).neg)))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro h
  have hsat := h (ULift.{u} Bool) (twoWorldCountermodel p) (.up true) trivial
  rw [DELKhFormula.satisfies_biimp] at hsat
  exact not_satisfies_kh_em_twoWorldCountermodel p (.up true)
    (hsat.mpr (validInModel_k_em_twoWorldCountermodel p (.up true) trivial))

/-- **Example (, failure of uniform substitution)**: `¬¬p → p` lies in
`InqKhL P`, whereas its uniform-substitution instance `¬¬(p ∨ ¬p) → (p ∨ ¬p)` does not. -/
theorem not_closed_subst_inqKhL (p : P) :
    ((IntFormula.var p).neg.neg.imp (.var p)) ∈ InqKhL P ∧
      (((IntFormula.var p).or (IntFormula.var p).neg).neg.neg.imp
        ((IntFormula.var p).or (IntFormula.var p).neg)) ∉ InqKhL P := by
  refine ⟨?_, ?_⟩
  · rw [mem_inqKhL_iff, DELKhFormula.valid_iff]
    intro W M _ _
    rw [DELKhFormula.satisfies_kh]
    let f : ResSpace P ((IntFormula.var p).neg.neg.imp (.var p)) := fun _ ↦ default
    refine ⟨f, (InfoModel.mem_modelRes_iff M _ f).mpr fun v _ ↦ ?_⟩
    exact (InfoModel.mem_actualRes_imp M v _ _ f).mpr fun x hx ↦ by
      by_cases hp : p ∈ M.val v
      · exact (InfoModel.mem_actualRes_var M v p default).mpr hp
      · have hemp : M.actualRes v (.var p) = ∅ := by
          ext a
          simp [InfoModel.mem_actualRes_var, hp]
        have hnon : (M.actualRes v (IntFormula.var p).neg).Nonempty := by
          rw [actualRes_neg_of_eq_empty M v (.var p) hemp]
          exact ⟨fBot P (.var p), rfl⟩
        rw [actualRes_neg_of_nonempty M v (IntFormula.var p).neg hnon] at hx
        exact hx.elim
  · rw [mem_inqKhL_iff, DELKhFormula.valid_iff]
    intro h
    have hsat := h (ULift.{u} Bool) (twoWorldCountermodel p) (.up true) trivial
    rw [DELKhFormula.satisfies_kh] at hsat
    obtain ⟨f, hf⟩ := hsat
    let α : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg
    have hnn : fBot P α.neg ∈ (twoWorldCountermodel p).modelRes α.neg.neg := by
      refine (InfoModel.mem_modelRes_iff (twoWorldCountermodel p) α.neg.neg _).mpr fun v _ ↦ ?_
      have hαne : ((twoWorldCountermodel p).actualRes v α).Nonempty := by
        cases hv : v.down
        · have hemp : (twoWorldCountermodel p).actualRes v (.var p) = ∅ := by
            ext a
            simp [InfoModel.mem_actualRes_var, hv]
          refine ⟨Sum.inr (fBot P (.var p)),
            (InfoModel.mem_actualRes_or (twoWorldCountermodel p) v _ _ _).mpr
              (Or.inr ⟨fBot P (.var p), ?_, rfl⟩)⟩
          rw [actualRes_neg_of_eq_empty (twoWorldCountermodel p) v (.var p) hemp]
          exact rfl
        · refine ⟨Sum.inl default,
            (InfoModel.mem_actualRes_or (twoWorldCountermodel p) v _ _ _).mpr
              (Or.inl ⟨default, (InfoModel.mem_actualRes_var _ _ _ _).mpr (by simp [hv]), rfl⟩)⟩
      have hneg : (twoWorldCountermodel p).actualRes v α.neg = ∅ :=
        actualRes_neg_of_nonempty (twoWorldCountermodel p) v α hαne
      rw [actualRes_neg_of_eq_empty (twoWorldCountermodel p) v α.neg hneg]
      exact rfl
    have hαres : f (fBot P α.neg) ∈ (twoWorldCountermodel p).modelRes α := by
      refine (InfoModel.mem_modelRes_iff (twoWorldCountermodel p) α _).mpr fun v hv ↦ ?_
      exact (InfoModel.mem_actualRes_imp (twoWorldCountermodel p) v α.neg.neg α f).mp
        ((InfoModel.mem_modelRes_iff (twoWorldCountermodel p) _ f).mp hf v hv)
        (fBot P α.neg) ((InfoModel.mem_modelRes_iff (twoWorldCountermodel p) _ _).mp hnn v hv)
    exact not_satisfies_kh_em_twoWorldCountermodel p (.up true) ⟨f (fBot P α.neg), hαres⟩

/-- **Proposition (, negated formula)**: `Kh ¬α ↔ K ¬α` is valid. -/
theorem valid_kh_neg_biimp_k_neg (α : IntFormula P) :
    ((DELKhFormula.kh α.neg).biimp (.k (.ofIntFormula α.neg))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have himp := DELKhFormula.valid_univ (valid_kh_imp_k α.neg) W M w hw
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp h
  · rw [DELKhFormula.satisfies_k] at h
    rw [DELKhFormula.satisfies_kh]
    refine ⟨fBot P α, (InfoModel.mem_modelRes_iff M α.neg (fBot P α)).mpr fun v hv ↦ ?_⟩
    have hemp : M.actualRes v α = ∅ :=
      (satisfies_ofIntFormula_neg_iff_actualRes_eq_empty M v α).mp (h v hv)
    rw [actualRes_neg_of_eq_empty M v α hemp]
    exact rfl

/-- **Proposition (, double negation)**: `Kh ¬¬α ↔ K α` is valid. -/
theorem valid_kh_neg_neg_biimp_k (α : IntFormula P) :
    ((DELKhFormula.kh α.neg.neg).biimp (.k (.ofIntFormula α))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  have h1 := DELKhFormula.valid_univ (valid_kh_neg_biimp_k_neg α.neg) W M w hw
  rw [DELKhFormula.satisfies_biimp] at h1 ⊢
  refine h1.trans ?_
  rw [DELKhFormula.satisfies_k, DELKhFormula.satisfies_k]
  refine forall₂_congr fun v _ ↦ ?_
  rw [DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_neg,
    DELKhFormula.satisfies_neg, DELKhFormula.satisfies_neg, not_not]

/-- Satisfaction of `Kh (var p)` holds iff `p` holds at all worlds of `M`. -/
lemma satisfies_kh_var_iff (M : InfoModel P W) (w : W) (p : P) :
    (DELKhFormula.kh (.var p)).Satisfies M w ↔ ∀ v ∈ M.worlds, p ∈ M.val v := by
  have h := DELKhFormula.valid_univ (valid_kh_var_biimp_k_var p) W M M.nonempty.some
    M.nonempty.some_mem
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_k] at h
  rw [satisfies_kh_iff_satisfies_kh M w M.nonempty.some (.var p), h]
  exact forall₂_congr fun v _ ↦ by rw [DELKhFormula.satisfies_var]

/-- Satisfaction of `Kh ¬α` holds iff `M.actualRes v α = ∅` at all worlds `v ∈ M.worlds`. -/
lemma satisfies_kh_neg_iff (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (DELKhFormula.kh α.neg).Satisfies M w ↔ ∀ v ∈ M.worlds, M.actualRes v α = ∅ := by
  have h := DELKhFormula.valid_univ (valid_kh_neg_biimp_k_neg α) W M M.nonempty.some
    M.nonempty.some_mem
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_k] at h
  rw [satisfies_kh_iff_satisfies_kh M w M.nonempty.some α.neg, h]
  exact forall₂_congr fun v _ ↦ satisfies_ofIntFormula_neg_iff_actualRes_eq_empty M v α

end KhVsKAndCounterexample

/-! ### Reduction Validities and Alternative Implication Semantics -/

section ReductionAndAlternativeImp

variable {P : Type u} {W : Type w}

/-- **Proposition (, falsum)**: `Kh ⊥ ↔ ⊥` is valid. -/
theorem valid_kh_bot_biimp_bot :
    ((DELKhFormula.kh (.bot : IntFormula P)).biimp .bot).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M _ _
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_bot]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, False.elim⟩
  have hmem := (InfoModel.mem_modelRes_iff M .bot x).mp hx M.nonempty.some M.nonempty.some_mem
  rwa [InfoModel.actualRes_bot] at hmem

/-- **Proposition (, disjunction)**:
`Kh (α ∨ β) ↔ Kh α ∨ Kh β` is valid. -/
theorem valid_kh_or_biimp_kh_or_kh (α β : IntFormula P) :
    ((DELKhFormula.kh (α.or β)).biimp ((DELKhFormula.kh α).or (DELKhFormula.kh β))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M _ _
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_or,
    DELKhFormula.satisfies_kh, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_kh]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hw₀ :=
      (InfoModel.mem_modelRes_iff M (α.or β) x).mp hx M.nonempty.some M.nonempty.some_mem
    rcases (InfoModel.mem_actualRes_or M M.nonempty.some α β x).mp hw₀ with
      ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
    · refine Or.inl ⟨a, (InfoModel.mem_modelRes_iff M α a).mpr fun v hv ↦ ?_⟩
      have hvx := (InfoModel.mem_modelRes_iff M (α.or β) (Sum.inl a)).mp hx v hv
      rcases (InfoModel.mem_actualRes_or M v α β (Sum.inl a)).mp hvx with
        ⟨a', ha', heq⟩ | ⟨_, _, hcon⟩
      · cases Sum.inl.inj heq
        exact ha'
      · cases hcon
    · refine Or.inr ⟨b, (InfoModel.mem_modelRes_iff M β b).mpr fun v hv ↦ ?_⟩
      have hvx := (InfoModel.mem_modelRes_iff M (α.or β) (Sum.inr b)).mp hx v hv
      rcases (InfoModel.mem_actualRes_or M v α β (Sum.inr b)).mp hvx with
        ⟨_, _, hcon⟩ | ⟨b', hb', heq⟩
      · cases hcon
      · cases Sum.inr.inj heq
        exact hb'
  · rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨Sum.inl a, (InfoModel.mem_modelRes_iff M (α.or β) (Sum.inl a)).mpr fun v hv ↦ ?_⟩
      exact (InfoModel.mem_actualRes_or M v α β (Sum.inl a)).mpr
        (Or.inl ⟨a, (InfoModel.mem_modelRes_iff M α a).mp ha v hv, rfl⟩)
    · refine ⟨Sum.inr b, (InfoModel.mem_modelRes_iff M (α.or β) (Sum.inr b)).mpr fun v hv ↦ ?_⟩
      exact (InfoModel.mem_actualRes_or M v α β (Sum.inr b)).mpr
        (Or.inr ⟨b, (InfoModel.mem_modelRes_iff M β b).mp hb v hv, rfl⟩)

/-- **Proposition (, conjunction)**:
`Kh (α ∧ β) ↔ Kh α ∧ Kh β` is valid. -/
theorem valid_kh_and_biimp_kh_and_kh (α β : IntFormula P) :
    ((DELKhFormula.kh (α.and β)).biimp ((DELKhFormula.kh α).and (DELKhFormula.kh β))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M _ _
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and,
    DELKhFormula.satisfies_kh, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_kh]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.1, ?_⟩, ⟨x.2, ?_⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), ?_⟩⟩
  · refine (InfoModel.mem_modelRes_iff M α x.1).mpr fun v hv ↦ ?_
    exact ((InfoModel.mem_actualRes_and M v α β x).mp
      ((InfoModel.mem_modelRes_iff M (α.and β) x).mp hx v hv)).1
  · refine (InfoModel.mem_modelRes_iff M β x.2).mpr fun v hv ↦ ?_
    exact ((InfoModel.mem_actualRes_and M v α β x).mp
      ((InfoModel.mem_modelRes_iff M (α.and β) x).mp hx v hv)).2
  · refine (InfoModel.mem_modelRes_iff M (α.and β) (a, b)).mpr fun v hv ↦ ?_
    exact (InfoModel.mem_actualRes_and M v α β (a, b)).mpr
      ⟨(InfoModel.mem_modelRes_iff M α a).mp ha v hv,
        (InfoModel.mem_modelRes_iff M β b).mp hb v hv⟩

/-- Reduction of `Kh (α ∨ β)` at satisfaction level. -/
lemma satisfies_kh_or_iff (M : InfoModel P W) (w : W) (α β : IntFormula P) :
    (DELKhFormula.kh (α.or β)).Satisfies M w ↔
      (DELKhFormula.kh α).Satisfies M w ∨ (DELKhFormula.kh β).Satisfies M w := by
  have h := DELKhFormula.valid_univ (valid_kh_or_biimp_kh_or_kh α β) W M M.nonempty.some
    M.nonempty.some_mem
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_or] at h
  rw [satisfies_kh_iff_satisfies_kh M w M.nonempty.some (α.or β), h,
    ← satisfies_kh_iff_satisfies_kh M w M.nonempty.some α,
    ← satisfies_kh_iff_satisfies_kh M w M.nonempty.some β]

/-- Reduction of `Kh (α ∧ β)` at satisfaction level. -/
lemma satisfies_kh_and_iff (M : InfoModel P W) (w : W) (α β : IntFormula P) :
    (DELKhFormula.kh (α.and β)).Satisfies M w ↔
      (DELKhFormula.kh α).Satisfies M w ∧ (DELKhFormula.kh β).Satisfies M w := by
  have h := DELKhFormula.valid_univ (valid_kh_and_biimp_kh_and_kh α β) W M M.nonempty.some
    M.nonempty.some_mem
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and] at h
  rw [satisfies_kh_iff_satisfies_kh M w M.nonempty.some (α.and β), h,
    ← satisfies_kh_iff_satisfies_kh M w M.nonempty.some α,
    ← satisfies_kh_iff_satisfies_kh M w M.nonempty.some β]

/-- **Proposition (, implication)**:
`Kh (α → β) ↔ K □ (Kh α → Kh β)` is valid. -/
theorem valid_kh_imp_biimp_k_box_imp (α β : IntFormula P) :
    ((DELKhFormula.kh (α.imp β)).biimp
      (.k (.box ((DELKhFormula.kh α).imp (DELKhFormula.kh β))))).Valid := by
  classical
  rw [DELKhFormula.valid_iff]
  intro W M _ _
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_k]
  refine ⟨fun ⟨f, hf⟩ v _ ↦ ?_, fun h ↦ ?_⟩
  · rw [DELKhFormula.satisfies_box]
    intro M' hsub _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_kh, DELKhFormula.satisfies_kh]
    rintro ⟨x, hx⟩
    refine ⟨f x, (InfoModel.mem_modelRes_iff M' β (f x)).mpr fun u hu ↦ ?_⟩
    have hsubV := (InfoModel.isSubmodel_iff.mp hsub).2 u hu
    have huM : u ∈ M.worlds := (InfoModel.isSubmodel_iff.mp hsub).1 hu
    have hxu : x ∈ M.actualRes u α := by
      rw [← actualRes_eq_of_val_eq hsubV α]
      exact (InfoModel.mem_modelRes_iff M' α x).mp hx u hu
    have hfx : f x ∈ M.actualRes u β :=
      (InfoModel.mem_actualRes_imp M u α β f).mp
        ((InfoModel.mem_modelRes_iff M (α.imp β) f).mp hf u huM) x hxu
    rwa [actualRes_eq_of_val_eq hsubV β]
  · let Wx : ResSpace P α → Set W := fun x ↦ {v ∈ M.worlds | x ∈ M.actualRes v α}
    have hy : ∀ x : ResSpace P α, (Wx x).Nonempty →
        ∃ y : ResSpace P β, ∀ v ∈ Wx x, y ∈ M.actualRes v β := by
      intro x hx
      obtain ⟨v, hv⟩ := hx
      have hv_box := h v hv.1
      rw [DELKhFormula.satisfies_box] at hv_box
      let hne : (Wx x).Nonempty := ⟨v, hv⟩
      let Mx : InfoModel P W := M.restrict (Wx x) hne
      have hsub : Mx.IsSubmodel M :=
        InfoModel.isSubmodel_restrict (s := Wx x) (fun _ hw ↦ hw.1) hne
      have hαx : (DELKhFormula.kh α).Satisfies Mx v := by
        rw [DELKhFormula.satisfies_kh]
        refine ⟨x, (InfoModel.mem_modelRes_iff Mx α x).mpr fun u hu ↦ ?_⟩
        dsimp only [Mx] at hu
        rw [InfoModel.restrict_worlds] at hu
        have heq : Mx.val u = M.val u := rfl
        rw [actualRes_eq_of_val_eq heq α]
        exact hu.2
      have hv_imp := hv_box Mx hsub hv
      rw [DELKhFormula.satisfies_imp] at hv_imp
      have hβx := hv_imp hαx
      rw [DELKhFormula.satisfies_kh] at hβx
      obtain ⟨y, hy⟩ := hβx
      refine ⟨y, fun u hu ↦ ?_⟩
      have heq : M.val u = Mx.val u := rfl
      rw [actualRes_eq_of_val_eq heq β]
      exact (InfoModel.mem_modelRes_iff Mx β y).mp hy u hu
    let f : ResSpace P (α.imp β) := fun x ↦
      if hx : (Wx x).Nonempty then Classical.choose (hy x hx) else default
    refine ⟨f, (InfoModel.mem_modelRes_iff M (α.imp β) f).mpr fun v hv ↦ ?_⟩
    rw [InfoModel.mem_actualRes_imp]
    intro x hx
    have hne : (Wx x).Nonempty := ⟨v, hv, hx⟩
    simpa [f, hne] using Classical.choose_spec (hy x hne) v ⟨hv, hx⟩

/-- **Proposition**: `M, w ⊨ Kh (α → β)` if and only if for
every submodel `M'` of `M`, `M' ⊨ Kh α` implies `M' ⊨ Kh β`. -/
theorem satisfies_kh_imp_iff_forall_isSubmodel (M : InfoModel P W) (w : W) (α β : IntFormula P) :
    (DELKhFormula.kh (α.imp β)).Satisfies M w ↔
      ∀ M' : InfoModel P W, M'.IsSubmodel M →
        (DELKhFormula.kh α).ValidInModel M' → (DELKhFormula.kh β).ValidInModel M' := by
  have hw₀ : M.nonempty.some ∈ M.worlds := M.nonempty.some_mem
  have hred := DELKhFormula.valid_univ (valid_kh_imp_biimp_k_box_imp α β) W M M.nonempty.some hw₀
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_k] at hred
  have hsame := satisfies_kh_iff_satisfies_kh M w M.nonempty.some (α.imp β)
  rw [hsame, hred]
  refine ⟨fun h M' hsub hα v hv' ↦ ?_, fun h v _ M' hsub hv' hα ↦ ?_⟩
  · have hvM : v ∈ M.worlds := (InfoModel.isSubmodel_iff.mp hsub).1 hv'
    have hbox := h v hvM
    rw [DELKhFormula.satisfies_box] at hbox
    have himp := hbox M' hsub hv'
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp (hα v hv')
  · have hαM' := (satisfies_kh_iff_validInModel hv' α).mp hα
    exact (satisfies_kh_iff_validInModel hv' β).mpr (h M' hsub hαM')

/-- Counterexample to the literal unprimed wording of  (L1004):
on `M = twoWorldCountermodel p` at `.up true`, taking `α = p ∨ ¬p` and `β = p`, the literal
unprimed condition `∀ M' ⊆ M, M ⊨ Kh α → M ⊨ Kh β` holds vacuously because `M ⊭ Kh α`, yet
`M, .up true ⊭ Kh (α → β)` since `M' = M.restrict {.up false}` satisfies `Kh α` and fails
`Kh β`. -/
theorem not_satisfies_kh_imp_biimp_forall_unprimed (p : P) :
    let M : InfoModel P (ULift.{u} Bool) := twoWorldCountermodel p
    let α : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg
    let β : IntFormula P := .var p
    ¬ ((DELKhFormula.kh (α.imp β)).Satisfies M (.up true) ↔
        ∀ M' : InfoModel P (ULift.{u} Bool), M'.IsSubmodel M →
          (DELKhFormula.kh α).ValidInModel M → (DELKhFormula.kh β).ValidInModel M) := by
  intro M α β hiff
  have hrhs : ∀ M' : InfoModel P (ULift.{u} Bool), M'.IsSubmodel M →
      (DELKhFormula.kh α).ValidInModel M → (DELKhFormula.kh β).ValidInModel M := fun _ _ hα ↦
    absurd (hα (.up true) trivial) (not_satisfies_kh_em_twoWorldCountermodel p (.up true))
  have hsat := hiff.mpr hrhs
  rw [satisfies_kh_imp_iff_forall_isSubmodel] at hsat
  have hne : ({ULift.up false} : Set (ULift.{u} Bool)).Nonempty := ⟨.up false, rfl⟩
  let M' : InfoModel P (ULift.{u} Bool) := M.restrict {.up false} hne
  have hsub : M'.IsSubmodel M := InfoModel.isSubmodel_restrict (Set.subset_univ _) hne
  have hα' : (DELKhFormula.kh α).ValidInModel M' := by
    intro u _
    rw [satisfies_kh_or_iff]
    refine Or.inr ((satisfies_kh_neg_iff M' u (.var p)).mpr fun v hv ↦ ?_)
    rw [InfoModel.restrict_worlds, Set.mem_singleton_iff] at hv
    subst hv
    ext x
    rw [InfoModel.mem_actualRes_var, InfoModel.restrict_val, twoWorldCountermodel_val]
    simp
  have hβ' := hsat M' hsub hα' (.up false) rfl
  rw [satisfies_kh_var_iff] at hβ'
  have hmem := hβ' (.up false) rfl
  rw [InfoModel.restrict_val, twoWorldCountermodel_val] at hmem
  simp at hmem

end ReductionAndAlternativeImp

end Papers.arxiv_2203_12253
