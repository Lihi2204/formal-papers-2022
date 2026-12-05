module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Logic.TeamSemantics.Inquisitive

/-!
# Information Models and Inquisitive Support Semantics (`arXiv:2203.12253`, Section 2)

Information (single-agent S5 epistemic) models `⟨W, V⟩`, full models, submodel restriction,
disjoint unions, the inquisitive support relation $\mathcal{M}, s \Vdash \alpha$ over propositional
formulas `IntFormula P`, downward closure, empty-state support, restriction irrelevance, and
exact correspondence with propositional team semantics `IntFormula.TeamModels`.

## Main declarations

- `Papers.arxiv_2203_12253.InfoModel`, `Papers.arxiv_2203_12253.InfoModel.IsFull`,
  `Papers.arxiv_2203_12253.InfoModel.fullModel`,
  `Papers.arxiv_2203_12253.InfoModel.restrict`,
  `Papers.arxiv_2203_12253.InfoModel.IsSubmodel`,
  `Papers.arxiv_2203_12253.InfoModel.disjUnion`,
  `Papers.arxiv_2203_12253.InfoModel.toAssignment`,
  `Papers.arxiv_2203_12253.InfoModel.toPropTeam`,
  `Papers.arxiv_2203_12253.infoModelOfAssignments`.
- `Papers.arxiv_2203_12253.InfoModel.Supports`,
  `Papers.arxiv_2203_12253.InfoModel.supports_iff_teamModels`,
  `Papers.arxiv_2203_12253.InfoModel.supports_eq_of_eqOn`,
  `Papers.arxiv_2203_12253.InfoModel.supports_restrict_iff`,
  `Papers.arxiv_2203_12253.InfoModel.supports_iff_of_restrict_eq`,
  `Papers.arxiv_2203_12253.InfoModel.supports_iff_forall_singleton_of_isStandard`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Language $\mathbf{PL}$ (L433–441): `IntFormula`, `IntFormula.neg`, `IntFormula.top`,
  `IntFormula.biimp`.
- Information models and full models (, L449–457): `InfoModel`, `InfoModel.IsFull`,
  `InfoModel.fullModel`.
- Support relation (, L459–469) & submodel restriction (,
  L1208–1222): `InfoModel.Supports`, `InfoModel.supports_eq_of_eqOn`,
  `InfoModel.supports_restrict_iff`, `InfoModel.supports_iff_of_restrict_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w w₁ w₂

/-! ### Information Models, Submodels, and Disjoint Unions -/

/-- An information (single-agent S5 epistemic) model `⟨W, V⟩` over propositional atoms `P`,
consisting of a nonempty set of possible worlds `worlds : Set W` and a valuation `val : W → Set P`.
-/
structure InfoModel (P : Type u) (W : Type w) where
  /-- Underlying set of possible worlds in the model. -/
  worlds : Set W
  /-- Nonemptiness of the world set. -/
  nonempty : worlds.Nonempty
  /-- Propositional valuation assigning to each world its set of true atoms. -/
  val : W → Set P

namespace InfoModel

section Basic

variable {P : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

@[ext]
lemma ext {M₁ M₂ : InfoModel P W} (hw : M₁.worlds = M₂.worlds) (hv : M₁.val = M₂.val) :
    M₁ = M₂ := by
  cases M₁; cases M₂; simp only [mk.injEq]; exact ⟨hw, hv⟩

/-- Canonical `Nonempty` instance on the subtype `M.worlds` of worlds in `M`. -/
instance instNonemptyWorlds (M : InfoModel P W) : Nonempty M.worlds :=
  ⟨⟨M.nonempty.some, M.nonempty.some_mem⟩⟩

/-- A model `M` is *full* if every subset of `P` is realized as `M.val w` for some `w ∈ M.worlds`.
-/
def IsFull (M : InfoModel P W) : Prop :=
  M.val '' M.worlds = Set.univ

lemma isFull_def (M : InfoModel P W) : M.IsFull = (M.val '' M.worlds = Set.univ) := rfl

@[simp, grind =]
theorem isFull_iff {M : InfoModel P W} :
    M.IsFull ↔ ∀ S : Set P, ∃ w ∈ M.worlds, M.val w = S := by
  simp [isFull_def, Set.eq_univ_iff_forall]

/-- The canonical full information model over `Set P` with `worlds = Set.univ` and `val = id`. -/
def fullModel (P : Type u) : InfoModel P (Set P) where
  worlds := Set.univ
  nonempty := ⟨∅, trivial⟩
  val := id

@[simp]
lemma fullModel_worlds (P : Type u) : (fullModel P).worlds = Set.univ := rfl

@[simp]
lemma fullModel_val (P : Type u) (S : Set P) : (fullModel P).val S = S := rfl

/-- The canonical full model `InfoModel.fullModel P` is full. -/
theorem isFull_fullModel (P : Type u) : (fullModel P).IsFull := by
  rw [isFull_iff]
  exact fun S ↦ ⟨S, trivial, rfl⟩

/-- Submodel restriction `M_s = ⟨s, V|_s⟩` for a nonempty state `s` (represented with carrier `W`,
restricting `worlds` to `s` and keeping `val`). -/
def restrict (M : InfoModel P W) (s : Set W) (hs : s.Nonempty) : InfoModel P W where
  worlds := s
  nonempty := hs
  val := M.val

@[simp]
lemma restrict_worlds (M : InfoModel P W) (s : Set W) (hs : s.Nonempty) :
    (M.restrict s hs).worlds = s := rfl

@[simp]
lemma restrict_val (M : InfoModel P W) (s : Set W) (hs : s.Nonempty) :
    (M.restrict s hs).val = M.val := rfl

/-- `M'` is a submodel of `M` (`M' ⊆ M`) if `M'.worlds ⊆ M.worlds` and `M'.val` agrees with
`M.val` on `M'.worlds`. -/
def IsSubmodel (M' M : InfoModel P W) : Prop :=
  M'.worlds ⊆ M.worlds ∧ ∀ w ∈ M'.worlds, M'.val w = M.val w

lemma isSubmodel_def (M' M : InfoModel P W) :
    M'.IsSubmodel M = (M'.worlds ⊆ M.worlds ∧ ∀ w ∈ M'.worlds, M'.val w = M.val w) := rfl

@[simp, grind =]
theorem isSubmodel_iff {M' M : InfoModel P W} :
    M'.IsSubmodel M ↔ M'.worlds ⊆ M.worlds ∧ ∀ w ∈ M'.worlds, M'.val w = M.val w := Iff.rfl

/-- Reflexivity of `InfoModel.IsSubmodel`. -/
theorem IsSubmodel.refl (M : InfoModel P W) : M.IsSubmodel M :=
  ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩

/-- Transitivity of `InfoModel.IsSubmodel`. -/
theorem IsSubmodel.trans {M₁ M₂ M₃ : InfoModel P W}
    (h₁₂ : M₁.IsSubmodel M₂) (h₂₃ : M₂.IsSubmodel M₃) : M₁.IsSubmodel M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun w hw ↦ (h₁₂.2 w hw).trans (h₂₃.2 w (h₁₂.1 hw))⟩

/-- Every state restriction `M.restrict s hs` with `s ⊆ M.worlds` is a submodel of `M`. -/
theorem isSubmodel_restrict {M : InfoModel P W} {s : Set W} (hsub : s ⊆ M.worlds)
    (hs : s.Nonempty) : (M.restrict s hs).IsSubmodel M :=
  ⟨hsub, fun _ _ ↦ rfl⟩

/-- Disjoint union `M ⊎ N` of two information models over `W₁ ⊕ W₂`. -/
def disjUnion (M : InfoModel P W₁) (N : InfoModel P W₂) : InfoModel P (W₁ ⊕ W₂) where
  worlds := Sum.inl '' M.worlds ∪ Sum.inr '' N.worlds
  nonempty :=
    let ⟨w, hw⟩ := M.nonempty
    ⟨Sum.inl w, Or.inl (Set.mem_image_of_mem Sum.inl hw)⟩
  val
    | Sum.inl w => M.val w
    | Sum.inr v => N.val v

lemma disjUnion_worlds (M : InfoModel P W₁) (N : InfoModel P W₂) :
    (M.disjUnion N).worlds = Sum.inl '' M.worlds ∪ Sum.inr '' N.worlds := rfl

@[simp]
lemma inl_mem_disjUnion_worlds {M : InfoModel P W₁} {N : InfoModel P W₂} {w : W₁} :
    Sum.inl w ∈ (M.disjUnion N).worlds ↔ w ∈ M.worlds := by
  simp [disjUnion]

@[simp]
lemma inr_mem_disjUnion_worlds {M : InfoModel P W₁} {N : InfoModel P W₂} {v : W₂} :
    Sum.inr v ∈ (M.disjUnion N).worlds ↔ v ∈ N.worlds := by
  simp [disjUnion]

@[simp]
lemma disjUnion_val_inl (M : InfoModel P W₁) (N : InfoModel P W₂) (w : W₁) :
    (M.disjUnion N).val (Sum.inl w) = M.val w := rfl

@[simp]
lemma disjUnion_val_inr (M : InfoModel P W₁) (N : InfoModel P W₂) (v : W₂) :
    (M.disjUnion N).val (Sum.inr v) = N.val v := rfl

/-- Boolean propositional assignment associated with world `w` in `M`. -/
noncomputable def toAssignment (M : InfoModel P W) (w : W) : PropAssignment P := by
  classical exact fun p ↦ decide (p ∈ M.val w)

@[simp, grind =]
theorem toAssignment_eq_true_iff (M : InfoModel P W) (w : W) (p : P) :
    M.toAssignment w p = true ↔ p ∈ M.val w := by
  classical simp [toAssignment]

/-- Propositional team corresponding to a state `s ⊆ M.worlds`. -/
noncomputable def toPropTeam (M : InfoModel P W) (s : Set W) : PropTeam P :=
  M.toAssignment '' (s ∩ M.worlds)

lemma toPropTeam_def (M : InfoModel P W) (s : Set W) :
    M.toPropTeam s = M.toAssignment '' (s ∩ M.worlds) := rfl

@[simp, grind =]
lemma mem_toPropTeam_iff {M : InfoModel P W} {s : Set W} {v : PropAssignment P} :
    v ∈ M.toPropTeam s ↔ ∃ w ∈ s, w ∈ M.worlds ∧ M.toAssignment w = v := by
  simp [toPropTeam_def, and_assoc]

@[simp]
lemma toPropTeam_empty (M : InfoModel P W) : M.toPropTeam ∅ = ∅ := by
  simp [toPropTeam]

lemma toPropTeam_mono {M : InfoModel P W} {s t : Set W} (hst : s ⊆ t) :
    M.toPropTeam s ⊆ M.toPropTeam t :=
  Set.image_mono (Set.inter_subset_inter_left M.worlds hst)

end Basic

end InfoModel

/-- Canonical information model on `PropAssignment P` whose worlds are all assignments. -/
def infoModelOfAssignments (P : Type u) : InfoModel P (PropAssignment P) where
  worlds := Set.univ
  nonempty := ⟨fun _ ↦ false, trivial⟩
  val w := {p | w p = true}

@[simp]
lemma infoModelOfAssignments_worlds (P : Type u) :
    (infoModelOfAssignments P).worlds = Set.univ := rfl

@[simp]
lemma mem_infoModelOfAssignments_val {P : Type u} (w : PropAssignment P) (p : P) :
    p ∈ (infoModelOfAssignments P).val w ↔ w p = true := Iff.rfl

@[simp]
lemma infoModelOfAssignments_toAssignment {P : Type u} (w : PropAssignment P) :
    (infoModelOfAssignments P).toAssignment w = w := by
  ext p
  exact Bool.eq_iff_iff.mpr (InfoModel.toAssignment_eq_true_iff _ _ _)

@[simp]
lemma infoModelOfAssignments_toPropTeam {P : Type u} (t : PropTeam P) :
    (infoModelOfAssignments P).toPropTeam t = t := by
  ext w
  simp [InfoModel.toPropTeam]

/-! ### Inquisitive Support Relation and Team-Semantics Bridge -/

namespace InfoModel

section Support

variable {P : Type u} {W : Type w}

/-- Inquisitive support relation `M, s ⊩ α` for a state `s : Set W` in an information model `M`.
-/
def Supports (M : InfoModel P W) (s : Set W) : IntFormula P → Prop
  | .var p => ∀ w ∈ s, p ∈ M.val w
  | .bot => s = ∅
  | .and α β => M.Supports s α ∧ M.Supports s β
  | .or α β => M.Supports s α ∨ M.Supports s β
  | .imp α β => ∀ t ⊆ s, M.Supports t α → M.Supports t β

lemma supports_def (M : InfoModel P W) (s : Set W) (α : IntFormula P) :
    M.Supports s α = match α with
      | .var p => ∀ w ∈ s, p ∈ M.val w
      | .bot => s = ∅
      | .and γ δ => M.Supports s γ ∧ M.Supports s δ
      | .or γ δ => M.Supports s γ ∨ M.Supports s δ
      | .imp γ δ => ∀ t ⊆ s, M.Supports t γ → M.Supports t δ := by
  cases α <;> rfl

@[simp, grind =]
lemma supports_var (M : InfoModel P W) (s : Set W) (p : P) :
    M.Supports s (.var p) ↔ ∀ w ∈ s, p ∈ M.val w := Iff.rfl

@[simp, grind =]
lemma supports_bot (M : InfoModel P W) (s : Set W) :
    M.Supports s .bot ↔ s = ∅ := Iff.rfl

@[simp, grind =]
lemma supports_and (M : InfoModel P W) (s : Set W) (α β : IntFormula P) :
    M.Supports s (α.and β) ↔ M.Supports s α ∧ M.Supports s β := Iff.rfl

@[simp, grind =]
lemma supports_or (M : InfoModel P W) (s : Set W) (α β : IntFormula P) :
    M.Supports s (α.or β) ↔ M.Supports s α ∨ M.Supports s β := Iff.rfl

@[simp, grind =]
lemma supports_imp (M : InfoModel P W) (s : Set W) (α β : IntFormula P) :
    M.Supports s (α.imp β) ↔ ∀ t ⊆ s, M.Supports t α → M.Supports t β := Iff.rfl

@[simp, grind =]
lemma supports_top (M : InfoModel P W) (s : Set W) : M.Supports s .top ↔ True := by
  simp [IntFormula.top_def]

lemma supports_neg (M : InfoModel P W) (s : Set W) (α : IntFormula P) :
    M.Supports s α.neg ↔ ∀ t ⊆ s, M.Supports t α → t = ∅ := by
  simp [IntFormula.neg_def]

@[simp, grind =]
lemma supports_biimp (M : InfoModel P W) (s : Set W) (α β : IntFormula P) :
    M.Supports s (α.biimp β) ↔ ∀ t ⊆ s, (M.Supports t α ↔ M.Supports t β) := by
  rw [IntFormula.biimp_def, supports_and, supports_imp, supports_imp]
  exact ⟨fun ⟨h₁, h₂⟩ t ht ↦ ⟨h₁ t ht, h₂ t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).mp, fun t ht ↦ (h t ht).mpr⟩⟩

/-- Persistency (downward closure) of inquisitive support. -/
theorem Supports.anti {M : InfoModel P W} {α : IntFormula P} {s t : Set W}
    (h : M.Supports t α) (hst : s ⊆ t) : M.Supports s α := by
  induction α generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | imp _ _ _ _ => exact fun r hrs hr ↦ h r (hrs.trans hst) hr

/-- Every formula is supported by the empty state `∅`. -/
@[simp]
theorem Supports.empty (M : InfoModel P W) (α : IntFormula P) : M.Supports ∅ α := by
  induction α with
  | var _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ ht _ ↦ (Set.subset_empty_iff.mp ht).symm ▸ ih₂

/-- On a singleton state `{w}`, support coincides with Boolean evaluation under
`M.toAssignment w`. -/
@[simp, grind =]
theorem supports_singleton_iff_eval (M : InfoModel P W) (w : W) (α : IntFormula P) :
    M.Supports {w} α ↔ α.eval (M.toAssignment w) = true := by
  induction α with
  | var p => simp
  | bot => simp [Set.singleton_ne_empty]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp ψ χ ihψ ihχ =>
    rw [supports_imp, IntFormula.eval_imp]
    refine ⟨fun h ↦ ?_, fun h t ht hψ ↦ ?_⟩
    · have h' : ψ.eval (M.toAssignment w) = true → χ.eval (M.toAssignment w) = true := by
        rw [← ihψ, ← ihχ]; exact h {w} Set.Subset.rfl
      cases hψv : ψ.eval (M.toAssignment w) <;> cases hχv : χ.eval (M.toAssignment w) <;>
        first | decide | (rw [hχv] at h'; exact absurd (h' hψv) (by decide))
    · rcases Set.subset_singleton_iff_eq.mp ht with rfl | rfl
      · exact Supports.empty M χ
      · rw [ihχ]; rw [ihψ] at hψ
        cases hχv : χ.eval (M.toAssignment w) <;> [exact absurd (hψ ▸ hχv ▸ h) (by decide); rfl]

/-- Flatness of negation in inquisitive semantics. -/
theorem supports_neg_iff_forall_singleton (M : InfoModel P W) (s : Set W) (α : IntFormula P) :
    M.Supports s α.neg ↔ ∀ w ∈ s, ¬ M.Supports {w} α := by
  rw [supports_neg]
  exact ⟨fun h w hw hwα ↦ Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw) hwα),
    fun h t hts htα ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hwt ↦
      h w (hts hwt) (htα.anti (Set.singleton_subset_iff.mpr hwt))⟩

/-- Support for `IntFormula.listOr l` when `l ≠ []`. -/
theorem supports_listOr_iff (M : InfoModel P W) (s : Set W) {l : List (IntFormula P)}
    (hl : l ≠ []) : M.Supports s (IntFormula.listOr l) ↔ ∃ α ∈ l, M.Supports s α := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [IntFormula.listOr_cons_cons, supports_or, ih (List.cons_ne_nil b bs)]
      simp

/-- Support for `IntFormula.bigOr f k`. -/
@[simp, grind =]
theorem supports_bigOr_iff (M : InfoModel P W) (s : Set W) (f : ℕ → IntFormula P) (k : ℕ) :
    M.Supports s (IntFormula.bigOr f k) ↔ ∃ i ≤ k, M.Supports s (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [IntFormula.bigOr_succ, supports_or, ih]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hik, hf⟩ ↦ ⟨i, hik.trans (Nat.le_succ k), hf⟩)
        (fun hf ↦ ⟨k + 1, le_rfl, hf⟩),
      fun ⟨i, hi, hf⟩ ↦ (Nat.lt_or_eq_of_le hi).elim
        (fun hlt ↦ Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hf⟩) (fun h ↦ Or.inr (h ▸ hf))⟩

/-- Exact equivalence between information-model support `M.Supports s α` and propositional team
semantics `α.TeamModels (M.toPropTeam s)` whenever `s ⊆ M.worlds`. -/
theorem supports_iff_teamModels {M : InfoModel P W} {s : Set W} (hs : s ⊆ M.worlds)
    (α : IntFormula P) : M.Supports s α ↔ α.TeamModels (M.toPropTeam s) := by
  induction α generalizing s with
  | var p =>
    simp only [supports_var, IntFormula.teamModels_var, toPropTeam, Set.mem_image,
      Set.mem_inter_iff, forall_exists_index, and_imp]
    refine ⟨fun h _ w hws _ heq ↦ ?_, fun h w hws ↦ ?_⟩
    · subst heq; exact (toAssignment_eq_true_iff M w p).mpr (h w hws)
    · exact (toAssignment_eq_true_iff M w p).mp (h _ w hws (hs hws) rfl)
  | bot =>
    simp only [supports_bot, IntFormula.teamModels_bot, toPropTeam, Set.image_eq_empty,
      Set.inter_eq_left.mpr hs]
  | and _ _ ih₁ ih₂ => simp [ih₁ hs, ih₂ hs]
  | or _ _ ih₁ ih₂ => simp [ih₁ hs, ih₂ hs]
  | imp ψ χ ihψ ihχ =>
    simp only [supports_imp, IntFormula.teamModels_imp]
    refine ⟨fun h r hr hψ ↦ ?_, fun h t hts hψ ↦ ?_⟩
    · let t : Set W := {w ∈ s | M.toAssignment w ∈ r}
      have hts : t ⊆ s := fun _ hw ↦ hw.1
      have htw : t ⊆ M.worlds := hts.trans hs
      have himg : M.toPropTeam t = r := by
        ext u
        simp only [toPropTeam, Set.mem_image, Set.mem_inter_iff, t, Set.mem_ofPred_eq]
        exact ⟨fun ⟨w, ⟨⟨_, hwu⟩, _⟩, heq⟩ ↦ heq ▸ hwu, fun hu ↦ by
          obtain ⟨w, ⟨hws, _⟩, heq⟩ := hr hu
          exact ⟨w, ⟨⟨hws, heq ▸ hu⟩, hs hws⟩, heq⟩⟩
      rw [← himg] at hψ ⊢
      exact (ihχ htw).mp (h t hts ((ihψ htw).mpr hψ))
    · exact (ihχ (hts.trans hs)).mpr (h (M.toPropTeam t) (toPropTeam_mono hts)
        ((ihψ (hts.trans hs)).mp hψ))

/-- Support irrelevance outside `s`: if `M₁` and `M₂` have the same valuation on `s`, then
`M₁.Supports s α ↔ M₂.Supports s α`. -/
theorem supports_eq_of_eqOn {M₁ M₂ : InfoModel P W} {s : Set W}
    (heq : ∀ w ∈ s, M₁.val w = M₂.val w) (α : IntFormula P) :
    M₁.Supports s α ↔ M₂.Supports s α := by
  induction α generalizing s with
  | var p =>
    simp only [supports_var]
    exact forall₂_congr fun w hw ↦ by rw [heq w hw]
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ heq) (ih₂ heq)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ heq) (ih₂ heq)
  | imp _ _ ih₁ ih₂ =>
    refine forall₂_congr fun t hts ↦ imp_congr ?_ ?_
    · exact ih₁ fun w hw ↦ heq w (hts hw)
    · exact ih₂ fun w hw ↦ heq w (hts hw)

/-- Support in `M` on a nonempty state `s` coincides with support in `M.restrict s hs`. -/
theorem supports_restrict_iff (M : InfoModel P W) (s : Set W) (hs : s.Nonempty)
    (α : IntFormula P) : (M.restrict s hs).Supports s α ↔ M.Supports s α :=
  @supports_eq_of_eqOn P W (M.restrict s hs) M s (fun _ _ ↦ rfl) α

/-- If two models have identical submodel restrictions on a nonempty state `s`, they support the
same formulas at `s`. -/
theorem supports_iff_of_restrict_eq {M₁ M₂ : InfoModel P W} {s : Set W}
    (hs₁ : s.Nonempty) (hs₂ : s.Nonempty)
    (h : M₁.restrict s hs₁ = M₂.restrict s hs₂) (α : IntFormula P) :
    M₁.Supports s α ↔ M₂.Supports s α :=
  @supports_eq_of_eqOn P W M₁ M₂ s (fun w _ ↦ congrFun (congrArg InfoModel.val h) w) α

/-- Standard (disjunction-free) formulas are flat under `InfoModel.Supports`. -/
theorem supports_iff_forall_singleton_of_isStandard {M : InfoModel P W} {s : Set W}
    {α : IntFormula P} (hα : α.IsStandard) :
    M.Supports s α ↔ ∀ w ∈ s, M.Supports {w} α := by
  induction α generalizing s with
  | var _ => simp
  | bot => simp [Set.eq_empty_iff_forall_notMem]
  | or _ _ => exact hα.elim
  | and _ _ ih₁ ih₂ =>
    rw [supports_and, ih₁ hα.1, ih₂ hα.2]
    exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
      fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩
  | imp _ _ _ ihχ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h t hts htψ ↦ ?_⟩
    rw [ihχ hα.2]
    exact fun w hwt ↦ h w (hts hwt) {w} Set.Subset.rfl (htψ.anti (Set.singleton_subset_iff.mpr hwt))

end Support

end InfoModel

end Papers.arxiv_2203_12253
