module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.InfoModels

/-!
# BHK Resolution Spaces and Actual Resolutions (`arXiv:2203.12253`, Section 3.1)

BHK-style potential resolution spaces (`ResSpace`) with constructive nonemptiness and
finiteness, world-, state-, and model-level actual resolutions
(`resOfSet`, `InfoModel.actualRes`, `InfoModel.stateRes`, `InfoModel.modelRes`,
), characterization of negation resolutions (`fBot`,
), and local valuation invariance.

## Main declarations

- `Papers.arxiv_2203_12253.ResSpace`, `Papers.arxiv_2203_12253.instUniqueResSpaceVar`,
  `Papers.arxiv_2203_12253.instUniqueResSpaceBot`,
  `Papers.arxiv_2203_12253.instInhabitedResSpace`,
  `Papers.arxiv_2203_12253.instDecidableEqResSpace`,
  `Papers.arxiv_2203_12253.instFintypeResSpace`,
  `Papers.arxiv_2203_12253.nonempty_resSpace`, `Papers.arxiv_2203_12253.finite_resSpace`.
- `Papers.arxiv_2203_12253.resOfSet`, `Papers.arxiv_2203_12253.InfoModel.actualRes`,
  `Papers.arxiv_2203_12253.InfoModel.stateRes`, `Papers.arxiv_2203_12253.InfoModel.modelRes`,
  `Papers.arxiv_2203_12253.fBot`, `Papers.arxiv_2203_12253.actualRes_neg_of_nonempty`,
  `Papers.arxiv_2203_12253.actualRes_neg_of_eq_empty`,
  `Papers.arxiv_2203_12253.actualRes_neg_eq_empty_iff`,
  `Papers.arxiv_2203_12253.actualRes_neg_nonempty_iff`,
  `Papers.arxiv_2203_12253.actualRes_eq_of_val_eq`.

## Source correspondence

Corresponds to Section 3.1 (, L688–762) of
`main.tex`:
- Resolution space (, L690–701): `ResSpace`.
- Nonemptiness and finiteness of resolution spaces (, L714–716):
  `nonempty_resSpace`, `finite_resSpace`.
- Actual resolutions (, L718–733): `resOfSet`, `InfoModel.actualRes`,
  `InfoModel.stateRes`, `InfoModel.modelRes`.
- Resolutions of negations (, L740–743): `fBot`,
  `actualRes_neg_of_nonempty`, `actualRes_neg_of_eq_empty`, `actualRes_neg_eq_empty_iff`,
  `actualRes_neg_nonempty_iff`.
- Valuation dependence of actual resolutions (, L760–762):
  `actualRes_eq_of_val_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w w₁ w₂

/-! ### Resolution Spaces -/

section ResSpace

variable {P : Type u}

/-- The BHK-style resolution space $\mathcal{S}(\alpha)$ of potential resolutions for a
propositional formula `α : IntFormula P`. -/
def ResSpace (P : Type u) : IntFormula P → Type u
  | .var p => {x : P // x = p}
  | .bot => {x : IntFormula P // x = .bot}
  | .or α β => ResSpace P α ⊕ ResSpace P β
  | .and α β => ResSpace P α × ResSpace P β
  | .imp α β => ResSpace P α → ResSpace P β

/-- The resolution space of an atomic proposition `p` is uniquely inhabited by `⟨p, rfl⟩`. -/
instance instUniqueResSpaceVar (p : P) : Unique (ResSpace P (.var p)) where
  default := ⟨p, rfl⟩
  uniq := fun ⟨_, hx⟩ ↦ Subtype.ext hx

/-- The resolution space of `⊥` is uniquely inhabited by `⟨.bot, rfl⟩`. -/
instance instUniqueResSpaceBot : Unique (ResSpace P .bot) where
  default := ⟨.bot, rfl⟩
  uniq := fun ⟨_, hx⟩ ↦ Subtype.ext hx

/-- Every resolution space `ResSpace P α` is canonically inhabited. -/
instance instInhabitedResSpace : (α : IntFormula P) → Inhabited (ResSpace P α)
  | .var p => ⟨⟨p, rfl⟩⟩
  | .bot => ⟨⟨.bot, rfl⟩⟩
  | .or α _ => ⟨Sum.inl (instInhabitedResSpace α).default⟩
  | .and α β => ⟨((instInhabitedResSpace α).default, (instInhabitedResSpace β).default)⟩
  | .imp _ β => ⟨fun _ ↦ (instInhabitedResSpace β).default⟩

/-- Every resolution space `ResSpace P α` has decidable equality and is finite, constructed
simultaneously without `[DecidableEq P]`. -/
def decidableEqAndFintypeResSpace :
    (α : IntFormula P) → DecidableEq (ResSpace P α) × Fintype (ResSpace P α)
  | .var p =>
      (fun a b ↦ isTrue (Subsingleton.elim a b),
        ⟨{⟨p, rfl⟩}, fun ⟨_, hx⟩ ↦ Finset.mem_singleton.mpr (Subtype.ext hx)⟩)
  | .bot =>
      (fun a b ↦ isTrue (Subsingleton.elim a b),
        ⟨{⟨.bot, rfl⟩}, fun ⟨_, hx⟩ ↦ Finset.mem_singleton.mpr (Subtype.ext hx)⟩)
  | .or α β =>
      let ⟨dα, fα⟩ := decidableEqAndFintypeResSpace α
      let ⟨dβ, fβ⟩ := decidableEqAndFintypeResSpace β
      (@instDecidableEqSum _ _ dα dβ,
        ⟨fα.elems.disjSum fβ.elems, by
          rintro (a | b)
          · exact Finset.mem_disjSum.mpr (Or.inl ⟨a, fα.complete a, rfl⟩)
          · exact Finset.mem_disjSum.mpr (Or.inr ⟨b, fβ.complete b, rfl⟩)⟩)
  | .and α β =>
      let ⟨dα, fα⟩ := decidableEqAndFintypeResSpace α
      let ⟨dβ, fβ⟩ := decidableEqAndFintypeResSpace β
      (@instDecidableEqProd _ _ dα dβ, @instFintypeProd _ _ fα fβ)
  | .imp α β =>
      let ⟨dα, fα⟩ := decidableEqAndFintypeResSpace α
      let ⟨dβ, fβ⟩ := decidableEqAndFintypeResSpace β
      (@Fintype.decidablePiFintype _ _ (fun _ ↦ dβ) fα,
        @Pi.instFintype _ _ dα fα (fun _ ↦ fβ))

/-- Every resolution space `ResSpace P α` has decidable equality (without `[DecidableEq P]`). -/
instance instDecidableEqResSpace (α : IntFormula P) : DecidableEq (ResSpace P α) :=
  (decidableEqAndFintypeResSpace α).1

/-- Every resolution space `ResSpace P α` is finite (without `[DecidableEq P]`). -/
instance instFintypeResSpace (α : IntFormula P) : Fintype (ResSpace P α) :=
  (decidableEqAndFintypeResSpace α).2

/-- **Proposition (, nonemptiness)**: For every propositional formula `α`,
its resolution space `ResSpace P α` is nonempty. -/
theorem nonempty_resSpace (α : IntFormula P) : (Set.univ : Set (ResSpace P α)).Nonempty :=
  ⟨default, trivial⟩

/-- **Proposition (, finiteness)**: For every propositional formula `α`,
its resolution space `ResSpace P α` is finite. -/
theorem finite_resSpace (α : IntFormula P) : (Set.univ : Set (ResSpace P α)).Finite :=
  Set.finite_univ

end ResSpace

/-! ### Actual Resolutions -/

section ActualRes

variable {P : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Actual resolutions of `α : IntFormula P` relative to an atomic truth set `S : Set P`. -/
def resOfSet (S : Set P) : (α : IntFormula P) → Set (ResSpace P α)
  | .var p => {x : ResSpace P (.var p) | x.1 ∈ S}
  | .bot => ∅
  | .or α β => Sum.inl '' resOfSet S α ∪ Sum.inr '' resOfSet S β
  | .and α β => resOfSet S α ×ˢ resOfSet S β
  | .imp α β => {f : ResSpace P α → ResSpace P β | ∀ x ∈ resOfSet S α, f x ∈ resOfSet S β}

lemma resOfSet_def (S : Set P) (α : IntFormula P) :
    resOfSet S α = match α with
      | .var p => {x : ResSpace P (.var p) | x.1 ∈ S}
      | .bot => ∅
      | .or β γ => Sum.inl '' resOfSet S β ∪ Sum.inr '' resOfSet S γ
      | .and β γ => resOfSet S β ×ˢ resOfSet S γ
      | .imp β γ => {f : ResSpace P β → ResSpace P γ | ∀ x ∈ resOfSet S β, f x ∈ resOfSet S γ} := by
  cases α <;> rfl

@[grind =]
lemma resOfSet_var (S : Set P) (p : P) [Decidable (p ∈ S)] :
    resOfSet S (.var p) = if p ∈ S then Set.univ else ∅ := by
  ext ⟨x, rfl⟩
  split_ifs with hp
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
  · exact ⟨fun h ↦ hp h, False.elim⟩

@[simp, grind =]
lemma mem_resOfSet_var (S : Set P) (p : P) (x : ResSpace P (.var p)) :
    x ∈ resOfSet S (.var p) ↔ p ∈ S := by
  rcases x with ⟨y, rfl⟩
  rfl

@[simp, grind =]
lemma resOfSet_bot (S : Set P) : resOfSet S (.bot : IntFormula P) = ∅ := rfl

@[simp, grind =]
lemma mem_resOfSet_or (S : Set P) (α β : IntFormula P) (x : ResSpace P (α.or β)) :
    x ∈ resOfSet S (α.or β) ↔
      (∃ a ∈ resOfSet S α, x = Sum.inl a) ∨ (∃ b ∈ resOfSet S β, x = Sum.inr b) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

@[simp, grind =]
lemma mem_resOfSet_and (S : Set P) (α β : IntFormula P) (x : ResSpace P (α.and β)) :
    x ∈ resOfSet S (α.and β) ↔ x.1 ∈ resOfSet S α ∧ x.2 ∈ resOfSet S β := Iff.rfl

@[simp, grind =]
lemma mem_resOfSet_imp (S : Set P) (α β : IntFormula P) (f : ResSpace P (α.imp β)) :
    f ∈ resOfSet S (α.imp β) ↔ ∀ x ∈ resOfSet S α, f x ∈ resOfSet S β := Iff.rfl

/-- Constant resolution function `f_⊥^α ∈ ResSpace P (¬ α)` sending every potential resolution of
`α` to the unique potential resolution of `⊥`. -/
def fBot (P : Type u) (α : IntFormula P) : ResSpace P α.neg :=
  fun _ ↦ default

lemma fBot_def (P : Type u) (α : IntFormula P) :
    fBot P α = (fun _ : ResSpace P α ↦ (default : ResSpace P .bot)) := rfl

/-- Any two potential resolutions of `¬ α` coincide with `fBot P α`. -/
theorem eq_fBot (α : IntFormula P) (f : ResSpace P α.neg) : f = fBot P α := by
  funext x
  exact Subsingleton.elim (f x) default

/-- If `resOfSet S α` is nonempty, then `resOfSet S α.neg = ∅`. -/
theorem resOfSet_neg_of_nonempty {S : Set P} {α : IntFormula P}
    (h : (resOfSet S α).Nonempty) : resOfSet S α.neg = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hf
  obtain ⟨x, hx⟩ := h
  exact hf x hx

/-- If `resOfSet S α = ∅`, then `resOfSet S α.neg = {fBot P α}`. -/
theorem resOfSet_neg_of_eq_empty {S : Set P} {α : IntFormula P}
    (h : resOfSet S α = ∅) : resOfSet S α.neg = {fBot P α} := by
  ext f
  refine ⟨fun _ ↦ Set.mem_singleton_iff.mpr (eq_fBot α f), fun _ x hx ↦ ?_⟩
  rw [h] at hx
  exact hx.elim

/-- `resOfSet S α.neg = ∅` if and only if `(resOfSet S α).Nonempty`. -/
theorem resOfSet_neg_eq_empty_iff (S : Set P) (α : IntFormula P) :
    resOfSet S α.neg = ∅ ↔ (resOfSet S α).Nonempty := by
  by_cases h : (resOfSet S α).Nonempty
  · simp [h, resOfSet_neg_of_nonempty h]
  · rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h, resOfSet_neg_of_eq_empty h]

/-- `(resOfSet S α.neg).Nonempty` if and only if `resOfSet S α = ∅`. -/
theorem resOfSet_neg_nonempty_iff (S : Set P) (α : IntFormula P) :
    (resOfSet S α.neg).Nonempty ↔ resOfSet S α = ∅ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, resOfSet_neg_eq_empty_iff, Set.not_nonempty_iff_eq_empty]

namespace InfoModel

/-- World-level actual resolution set $\mathcal{R}(w, \alpha)$ in an information model `M`. -/
def actualRes (M : InfoModel P W) (w : W) (α : IntFormula P) : Set (ResSpace P α) :=
  resOfSet (M.val w) α

lemma actualRes_def (M : InfoModel P W) (w : W) (α : IntFormula P) :
    M.actualRes w α = resOfSet (M.val w) α := rfl

@[grind =]
lemma actualRes_var (M : InfoModel P W) (w : W) (p : P) [Decidable (p ∈ M.val w)] :
    M.actualRes w (.var p) = if p ∈ M.val w then Set.univ else ∅ :=
  resOfSet_var (M.val w) p

@[simp, grind =]
lemma mem_actualRes_var (M : InfoModel P W) (w : W) (p : P) (x : ResSpace P (.var p)) :
    x ∈ M.actualRes w (.var p) ↔ p ∈ M.val w :=
  mem_resOfSet_var (M.val w) p x

@[simp, grind =]
lemma actualRes_bot (M : InfoModel P W) (w : W) :
    M.actualRes w (.bot : IntFormula P) = ∅ := rfl

@[simp, grind =]
lemma mem_actualRes_or (M : InfoModel P W) (w : W) (α β : IntFormula P)
    (x : ResSpace P (α.or β)) :
    x ∈ M.actualRes w (α.or β) ↔
      (∃ a ∈ M.actualRes w α, x = Sum.inl a) ∨ (∃ b ∈ M.actualRes w β, x = Sum.inr b) :=
  mem_resOfSet_or (M.val w) α β x

@[simp, grind =]
lemma mem_actualRes_and (M : InfoModel P W) (w : W) (α β : IntFormula P)
    (x : ResSpace P (α.and β)) :
    x ∈ M.actualRes w (α.and β) ↔ x.1 ∈ M.actualRes w α ∧ x.2 ∈ M.actualRes w β := Iff.rfl

@[simp, grind =]
lemma mem_actualRes_imp (M : InfoModel P W) (w : W) (α β : IntFormula P)
    (f : ResSpace P (α.imp β)) :
    f ∈ M.actualRes w (α.imp β) ↔ ∀ x ∈ M.actualRes w α, f x ∈ M.actualRes w β := Iff.rfl

/-- State-level actual resolution set
$\mathcal{R}(U, \alpha) = \bigcap_{w \in U} \mathcal{R}(w, \alpha)$. -/
def stateRes (M : InfoModel P W) (U : Set W) (α : IntFormula P) : Set (ResSpace P α) :=
  ⋂ w ∈ U, M.actualRes w α

lemma stateRes_def (M : InfoModel P W) (U : Set W) (α : IntFormula P) :
    M.stateRes U α = ⋂ w ∈ U, M.actualRes w α := rfl

@[simp, grind =]
lemma mem_stateRes_iff (M : InfoModel P W) (U : Set W) (α : IntFormula P) (x : ResSpace P α) :
    x ∈ M.stateRes U α ↔ ∀ w ∈ U, x ∈ M.actualRes w α := by
  simp [stateRes_def]

/-- Model-level actual resolution set
$\mathcal{R}(\mathcal{M}, \alpha) = \mathcal{R}(W_{\mathcal{M}}, \alpha)$. -/
def modelRes (M : InfoModel P W) (α : IntFormula P) : Set (ResSpace P α) :=
  M.stateRes M.worlds α

lemma modelRes_def (M : InfoModel P W) (α : IntFormula P) :
    M.modelRes α = M.stateRes M.worlds α := rfl

@[simp, grind =]
lemma mem_modelRes_iff (M : InfoModel P W) (α : IntFormula P) (x : ResSpace P α) :
    x ∈ M.modelRes α ↔ ∀ w ∈ M.worlds, x ∈ M.actualRes w α := by
  simp [modelRes_def]

end InfoModel

/-- **Proposition (, nonempty case)**: If `M.actualRes w α` is nonempty,
then `M.actualRes w α.neg = ∅`. -/
theorem actualRes_neg_of_nonempty (M : InfoModel P W) (w : W) (α : IntFormula P)
    (h : (M.actualRes w α).Nonempty) : M.actualRes w α.neg = ∅ :=
  resOfSet_neg_of_nonempty h

/-- **Proposition (, empty case)**: If `M.actualRes w α = ∅`, then
`M.actualRes w α.neg = {fBot P α}` (a fixed singleton independent of `M` and `w`). -/
theorem actualRes_neg_of_eq_empty (M : InfoModel P W) (w : W) (α : IntFormula P)
    (h : M.actualRes w α = ∅) : M.actualRes w α.neg = {fBot P α} :=
  resOfSet_neg_of_eq_empty h

/-- **Proposition (, empty equivalence)**: `M.actualRes w α.neg = ∅` if and
only if `(M.actualRes w α).Nonempty`. -/
theorem actualRes_neg_eq_empty_iff (M : InfoModel P W) (w : W) (α : IntFormula P) :
    M.actualRes w α.neg = ∅ ↔ (M.actualRes w α).Nonempty :=
  resOfSet_neg_eq_empty_iff (M.val w) α

/-- **Proposition (, nonemptiness equivalence)**:
`(M.actualRes w α.neg).Nonempty` if and only if `M.actualRes w α = ∅`. -/
theorem actualRes_neg_nonempty_iff (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (M.actualRes w α.neg).Nonempty ↔ M.actualRes w α = ∅ :=
  resOfSet_neg_nonempty_iff (M.val w) α

/-- **Proposition**: Actual resolutions depend only on the local atomic
valuation: if `M.val w = N.val v`, then `M.actualRes w α = N.actualRes v α`. -/
theorem actualRes_eq_of_val_eq {M : InfoModel P W₁} {N : InfoModel P W₂} {w : W₁} {v : W₂}
    (h : M.val w = N.val v) (α : IntFormula P) :
    M.actualRes w α = N.actualRes v α := by
  rw [InfoModel.actualRes_def, InfoModel.actualRes_def, h]

end ActualRes

end Papers.arxiv_2203_12253
