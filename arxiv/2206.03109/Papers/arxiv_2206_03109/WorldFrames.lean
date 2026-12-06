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

public import Papers.arxiv_2206_03109.SyntaxSemantics
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Bounded Relevant Frames, Possible Worlds, W-Models, and C-Variants

Bounded Routley–Meyer frames and models, classical possible worlds, `W`-frames and `W`-models,
classical truth-table behavior of negation and implication at possible worlds, and C-variants of
modular frame conditions.

## Main declarations

- `Papers.arxiv_2206_03109.BoundedFrame`, `Papers.arxiv_2206_03109.BoundedModel`:
  bounded Routley–Meyer frames and models with top `⊤` verifying all formulas and bottom `⊥`
  falsifying all formulas.
- `Papers.arxiv_2206_03109.boundedModel_satisfies_top`,
  `Papers.arxiv_2206_03109.boundedModel_not_satisfies_bot`: universal truth at `⊤` and
  universal falsity at `⊥` in bounded models.
- `Papers.arxiv_2206_03109.BoundedFrame.IsPossibleWorld`: predicate characterizing states that
  behave classically with respect to negation and implication.
- `Papers.arxiv_2206_03109.WFrame`, `Papers.arxiv_2206_03109.WModel`: bounded frames and models
  equipped with a designated set `W` of possible worlds such that `(F, Q_L(W))` is an `L`-frame.
- `Papers.arxiv_2206_03109.wModel_valid_boxL_iff_toLModel_valid`,
  `Papers.arxiv_2206_03109.wModel_valid_boxL_imp_iff`: reduction of `□_L`-validity in a `W`-model
  to validity in its induced `L`-model and semantic deduction for `□_L (φ → ψ)`.
- `Papers.arxiv_2206_03109.isPossibleWorld_satisfies_neg_iff`,
  `Papers.arxiv_2206_03109.isPossibleWorld_satisfies_imp_iff`,
  `Papers.arxiv_2206_03109.WModel.satisfies_world_neg_iff`,
  `Papers.arxiv_2206_03109.WModel.satisfies_world_imp_iff`: classical truth tables for `¬`
  and `→` at possible worlds.
- `Papers.arxiv_2206_03109.WFrame.SatisfiesCond`,
  `Papers.arxiv_2206_03109.WFrame.SatisfiesConds`: C-variants of modular frame conditions on
  `W`-frames.

## Source correspondence

Corresponds to Section 4 (`main.tex:289–392`) of `arXiv:2206.03109v1`:
- Definition 4.1 (`main.tex:293–305`): `BoundedFrame`, `BoundedModel`.
- Lemma 4.2 (`main.tex:309–320`): `boundedModel_satisfies_top`,
  `boundedModel_not_satisfies_bot`.
- Definition 4.3 (`main.tex:323–331`): `BoundedFrame.IsPossibleWorld`.
- Definition 4.4 (`main.tex:333–340`): `WFrame`, `WModel`, `WFrame.qlImage`, `WFrame.toLFrame`.
- Definition 4.5 (`main.tex:344–346`): `WModel.Valid`.
- Lemma 4.6 (`main.tex:348–356`): `wModel_valid_boxL_imp_iff`.
- Proposition 4.7 (`main.tex:358–367`): `isPossibleWorld_satisfies_neg_iff`,
  `isPossibleWorld_satisfies_imp_iff`, `WModel.satisfies_world_neg_iff`,
  `WModel.satisfies_world_imp_iff`.
- Definition 4.8 (C-variants, `main.tex:371–375`): `WFrame.SatisfiesCond`, `WFrame.SatisfiesConds`.
-/

public section

namespace Papers.arxiv_2206_03109

/-! ### Bounded Frames, Bounded Models, and Possible Worlds -/

/-- A bounded Routley–Meyer frame `F` over a bounded poset `(S, ≤, ⊥, ⊤)` satisfying the boundary
laws `⊤* = ⊥`, `⊥* = ⊤`, `Q_{(L)} ⊥ ⊥`, `Q_{(L)} ⊤ s → s = ⊤`, `R ⊥ ⊤ ⊥`, and
`R ⊤ s t → s = ⊥ ∨ t = ⊤`. -/
@[ext]
structure BoundedFrame (S : Type*) [PartialOrder S] [BoundedOrder S] extends Frame S where
  /-- Routley star maps top to bottom: `⊤* = ⊥`. -/
  star_top : star ⊤ = ⊥
  /-- Routley star maps bottom to top: `⊥* = ⊤`. -/
  star_bot : star ⊥ = ⊤
  /-- Bottom is `Q`-accessible from bottom: `Q ⊥ ⊥`. -/
  Q_bot_bot : (⊥, ⊥) ∈ QSet
  /-- Bottom is `Q_L`-accessible from bottom: `Q_L ⊥ ⊥`. -/
  QL_bot_bot : (⊥, ⊥) ∈ QLSet
  /-- Only top is `Q`-accessible from top: `Q ⊤ s → s = ⊤`. -/
  Q_top_eq : ∀ {s}, (⊤, s) ∈ QSet → s = ⊤
  /-- Only top is `Q_L`-accessible from top: `Q_L ⊤ s → s = ⊤`. -/
  QL_top_eq : ∀ {s}, (⊤, s) ∈ QLSet → s = ⊤
  /-- Ternary combination holds on `(⊥, ⊤, ⊥)`: `R ⊥ ⊤ ⊥`. -/
  R_bot_top_bot : (⊥, ⊤, ⊥) ∈ RSet
  /-- Ternary combination at `⊤` forces `s = ⊥` or `t = ⊤`: `R ⊤ s t → s = ⊥ ∨ t = ⊤`. -/
  R_top_eq : ∀ {s t}, (⊤, s, t) ∈ RSet → s = ⊥ ∨ t = ⊤

namespace BoundedFrame

section Properties
variable {S : Type*} [PartialOrder S] [BoundedOrder S] (F : BoundedFrame S)

/-- Ternary combination holds for all `s, t` when the first argument is `⊥`. -/
lemma R_bot_left (s t : S) : F.R ⊥ s t :=
  F.R_mono_right bot_le (F.R_anti_mid le_top F.R_bot_top_bot)

/-- Epistemic accessibility `Q ⊥ s` holds for all `s`. -/
lemma Q_bot_right (s : S) : F.Q ⊥ s :=
  F.Q_mono_right bot_le F.Q_bot_bot

/-- Auxiliary accessibility `Q_L ⊥ s` holds for all `s`. -/
lemma QL_bot_right (s : S) : F.QL ⊥ s :=
  F.QL_mono_right bot_le F.QL_bot_bot

/-- An element `w : S` of a bounded frame `F` is a possible world iff `w* = w`, `R w w w`,
and `R w s t` implies `s = ⊥ ∨ w ≤ t` as well as `t = ⊤ ∨ s ≤ w*`. -/
@[expose] def IsPossibleWorld (w : S) : Prop :=
  F.star w = w ∧ F.R w w w ∧
    (∀ {s t}, F.R w s t → s = ⊥ ∨ w ≤ t) ∧
    (∀ {s t}, F.R w s t → t = ⊤ ∨ s ≤ F.star w)

/-- Definitional unfolding of `BoundedFrame.IsPossibleWorld`. -/
lemma isPossibleWorld_def (w : S) :
    F.IsPossibleWorld w =
      (F.star w = w ∧ F.R w w w ∧
        (∀ {s t}, F.R w s t → s = ⊥ ∨ w ≤ t) ∧
        (∀ {s t}, F.R w s t → t = ⊤ ∨ s ≤ F.star w)) := rfl

/-- Characterization of `BoundedFrame.IsPossibleWorld`. -/
@[simp, grind =] lemma isPossibleWorld_iff (w : S) :
    F.IsPossibleWorld w ↔
      F.star w = w ∧ F.R w w w ∧
        (∀ {s t}, F.R w s t → s = ⊥ ∨ w ≤ t) ∧
        (∀ {s t}, F.R w s t → t = ⊤ ∨ s ≤ F.star w) := Iff.rfl

end Properties
end BoundedFrame

/-- A bounded model `M = (F, V)` based on a bounded frame `F` together with an upward-closed
valuation `V` satisfying `⊥ ∉ V(p)` and `⊤ ∈ V(p)` for every propositional variable `p`. -/
@[ext]
structure BoundedModel (S Pr : Type*) [PartialOrder S] [BoundedOrder S] where
  /-- Underlying bounded frame. -/
  frame : BoundedFrame S
  /-- Upward-closed valuation on propositional variables. -/
  val : Pr → Set S
  /-- Upward-closure condition `V(p) ∈ S(↑)` for every propositional variable. -/
  val_upper : ∀ p, IsUpperSet (val p)
  /-- Bottom situation falsifies every propositional variable: `⊥ ∉ V(p)`. -/
  val_bot : ∀ p, ⊥ ∉ val p
  /-- Top situation verifies every propositional variable: `⊤ ∈ V(p)`. -/
  val_top : ∀ p, ⊤ ∈ val p

namespace BoundedModel

section Projections
variable {S Pr : Type*} [PartialOrder S] [BoundedOrder S] (M : BoundedModel S Pr)

/-- Underlying `Model` of a `BoundedModel`. -/
@[expose] def toModel : Model S Pr := ⟨M.frame.toFrame, M.val, M.val_upper⟩

/-- Definitional unfolding of `BoundedModel.toModel`. -/
lemma toModel_def : M.toModel = ⟨M.frame.toFrame, M.val, M.val_upper⟩ := rfl

/-- Frame projection of `BoundedModel.toModel`. -/
@[simp, grind =] lemma toModel_frame : M.toModel.frame = M.frame.toFrame := rfl

/-- Valuation projection of `BoundedModel.toModel`. -/
@[simp, grind =] lemma toModel_val : M.toModel.val = M.val := rfl

end Projections
end BoundedModel

private lemma boundedModel_top_and_bot {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : BoundedModel S Pr) (φ : Formula Pr) :
    M.toModel.Satisfies ⊤ φ ∧ ¬ M.toModel.Satisfies ⊥ φ := by
  induction φ with
  | var p =>
    rw [Model.satisfies_var, Model.satisfies_var, M.toModel_val]
    exact ⟨M.val_top p, M.val_bot p⟩
  | and φ ψ ihφ ihψ =>
    rw [Model.satisfies_and, Model.satisfies_and]
    exact ⟨⟨ihφ.1, ihψ.1⟩, fun h => ihφ.2 h.1⟩
  | or φ ψ ihφ ihψ =>
    rw [Model.satisfies_or, Model.satisfies_or]
    exact ⟨Or.inl ihφ.1, fun h => h.elim ihφ.2 ihψ.2⟩
  | imp φ ψ ihφ ihψ =>
    rw [Model.satisfies_imp, Model.satisfies_imp]
    refine ⟨fun s t hst hs => ?_, fun h => ihψ.2 (h ⊤ ⊥ M.frame.R_bot_top_bot ihφ.1)⟩
    rcases M.frame.R_top_eq hst with rfl | rfl
    · exact False.elim (ihφ.2 hs)
    · exact ihψ.1
  | neg φ ihφ =>
    rw [Model.satisfies_neg, Model.satisfies_neg]
    change ¬ M.toModel.Satisfies (M.frame.star ⊤) φ ∧
      ¬ ¬ M.toModel.Satisfies (M.frame.star ⊥) φ
    rw [M.frame.star_top, M.frame.star_bot]
    exact ⟨ihφ.2, not_not.mpr ihφ.1⟩
  | box φ ihφ =>
    rw [Model.satisfies_box, Model.satisfies_box]
    refine ⟨fun s hs => ?_, fun h => ihφ.2 (h ⊥ M.frame.Q_bot_bot)⟩
    obtain rfl := M.frame.Q_top_eq hs
    exact ihφ.1
  | boxL φ ihφ =>
    rw [Model.satisfies_boxL, Model.satisfies_boxL]
    refine ⟨fun s hs => ?_, fun h => ihφ.2 (h ⊥ M.frame.QL_bot_bot)⟩
    obtain rfl := M.frame.QL_top_eq hs
    exact ihφ.1

/-- Every formula is satisfied at the top state `⊤` of a bounded model. -/
theorem boundedModel_satisfies_top {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : BoundedModel S Pr) (φ : Formula Pr) : M.toModel.Satisfies ⊤ φ :=
  (boundedModel_top_and_bot M φ).1

/-- No formula is satisfied at the bottom state `⊥` of a bounded model. -/
theorem boundedModel_not_satisfies_bot {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : BoundedModel S Pr) (φ : Formula Pr) : ¬ M.toModel.Satisfies ⊥ φ :=
  (boundedModel_top_and_bot M φ).2

/-! ### W-Frames, W-Models, and Classical Connectives at Possible Worlds -/

/-- A `W`-frame `F = (F₀, W)` expanding a bounded frame `F₀` with a designated set `W` of
possible worlds such that `Q_L(W)` satisfies order compatibility and local reflexivity. -/
@[ext]
structure WFrame (S : Type*) [PartialOrder S] [BoundedOrder S] extends BoundedFrame S where
  /-- Designated set `W` of classical possible worlds. -/
  W : Set S
  /-- Every state in `W` is a possible world. -/
  W_worlds : ∀ w ∈ W, toBoundedFrame.IsPossibleWorld w
  /-- Order compatibility via `Q_L`-access from `W`: `w ∈ W ∧ Q_L w u ∧ R u s t → s ≤ t`. -/
  QL_world_order : ∀ {w u s t}, w ∈ W → (w, u) ∈ QLSet → (u, s, t) ∈ RSet → s ≤ t
  /-- Local reflexivity witness via `Q_L`-access from `W`. -/
  QL_world_refl : ∀ s, ∃ w ∈ W, ∃ u, (w, u) ∈ QLSet ∧ (u, s, s) ∈ RSet

namespace WFrame

section InducedLFrame
variable {S : Type*} [PartialOrder S] [BoundedOrder S] (F : WFrame S)

/-- Image `Q_L(W) = { u | ∃ w ∈ W, Q_L w u }` of the designated world set `W` under `Q_L`. -/
@[expose] def qlImage : Set S := { u | ∃ w ∈ F.W, F.QL w u }

/-- Definitional unfolding of `WFrame.qlImage`. -/
lemma qlImage_def : F.qlImage = { u | ∃ w ∈ F.W, F.QL w u } := rfl

/-- Membership characterization for `WFrame.qlImage`. -/
@[simp, grind =] lemma mem_qlImage_iff (u : S) :
    u ∈ F.qlImage ↔ ∃ w ∈ F.W, F.QL w u := Iff.rfl

/-- `F.qlImage` is upward closed under `≤`. -/
lemma isUpperSet_qlImage : IsUpperSet F.qlImage := by
  intro u u' huu' ⟨w, hwW, hwu⟩
  exact ⟨w, hwW, F.QL_mono_right huu' hwu⟩

/-- Underlying `L`-frame `(F, Q_L(W))` induced by a `W`-frame `F`. -/
@[expose] def toLFrame : LFrame S where
  toFrame := F.toFrame
  L := F.qlImage
  L_upper := F.isUpperSet_qlImage
  L_refl_witness s := by
    obtain ⟨w, hwW, u, hwu, hur⟩ := F.QL_world_refl s
    exact ⟨u, ⟨w, hwW, hwu⟩, hur⟩
  L_order := by
    intro u s t ⟨w, hwW, hwu⟩ hur
    exact F.QL_world_order hwW hwu hur

/-- Definitional unfolding of `WFrame.toLFrame`. -/
lemma toLFrame_def :
    F.toLFrame =
      { toFrame := F.toFrame
        L := F.qlImage
        L_upper := F.isUpperSet_qlImage
        L_refl_witness := fun s => by
          obtain ⟨w, hwW, u, hwu, hur⟩ := F.QL_world_refl s
          exact ⟨u, ⟨w, hwW, hwu⟩, hur⟩
        L_order := fun ⟨w, hwW, hwu⟩ hur => F.QL_world_order hwW hwu hur } := rfl

/-- Underlying `Frame` projection of `WFrame.toLFrame`. -/
@[simp, grind =] lemma toLFrame_toFrame : F.toLFrame.toFrame = F.toFrame := rfl

/-- Designated set `L` of `WFrame.toLFrame` is `F.qlImage`. -/
@[simp, grind =] lemma toLFrame_L : F.toLFrame.L = F.qlImage := rfl

end InducedLFrame
end WFrame

/-- A `W`-model `M = (F, V)` based on a `W`-frame `F` together with an upward-closed valuation
satisfying `⊥ ∉ V(p)` and `⊤ ∈ V(p)` for every propositional variable `p`. -/
@[ext]
structure WModel (S Pr : Type*) [PartialOrder S] [BoundedOrder S] where
  /-- Underlying `W`-frame. -/
  frame : WFrame S
  /-- Upward-closed valuation on propositional variables. -/
  val : Pr → Set S
  /-- Upward-closure condition `V(p) ∈ S(↑)` for every propositional variable. -/
  val_upper : ∀ p, IsUpperSet (val p)
  /-- Bottom situation falsifies every propositional variable: `⊥ ∉ V(p)`. -/
  val_bot : ∀ p, ⊥ ∉ val p
  /-- Top situation verifies every propositional variable: `⊤ ∈ V(p)`. -/
  val_top : ∀ p, ⊤ ∈ val p

namespace WModel

section Validity
variable {S Pr : Type*} [PartialOrder S] [BoundedOrder S] (M : WModel S Pr)

/-- Underlying `BoundedModel` of a `WModel`. -/
@[expose] def toBoundedModel : BoundedModel S Pr :=
  ⟨M.frame.toBoundedFrame, M.val, M.val_upper, M.val_bot, M.val_top⟩

/-- Definitional unfolding of `WModel.toBoundedModel`. -/
lemma toBoundedModel_def :
    M.toBoundedModel = ⟨M.frame.toBoundedFrame, M.val, M.val_upper, M.val_bot, M.val_top⟩ := rfl

/-- Frame projection of `WModel.toBoundedModel`. -/
@[simp, grind =] lemma toBoundedModel_frame :
    M.toBoundedModel.frame = M.frame.toBoundedFrame := rfl

/-- Valuation projection of `WModel.toBoundedModel`. -/
@[simp, grind =] lemma toBoundedModel_val : M.toBoundedModel.val = M.val := rfl

/-- Underlying `Model` of a `WModel`. -/
@[expose] def toModel : Model S Pr := ⟨M.frame.toFrame, M.val, M.val_upper⟩

/-- Definitional unfolding of `WModel.toModel`. -/
lemma toModel_def : M.toModel = ⟨M.frame.toFrame, M.val, M.val_upper⟩ := rfl

/-- Frame projection of `WModel.toModel`. -/
@[simp, grind =] lemma toModel_frame : M.toModel.frame = M.frame.toFrame := rfl

/-- Valuation projection of `WModel.toModel`. -/
@[simp, grind =] lemma toModel_val : M.toModel.val = M.val := rfl

/-- Underlying `Model` of `M.toBoundedModel` coincides with `M.toModel`. -/
@[simp, grind =] lemma toBoundedModel_toModel : M.toBoundedModel.toModel = M.toModel := rfl

/-- Induced `LModel` of a `WModel` over `Q_L(W)`. -/
@[expose] def toLModel : LModel S Pr := ⟨M.frame.toLFrame, M.val, M.val_upper⟩

/-- Definitional unfolding of `WModel.toLModel`. -/
lemma toLModel_def : M.toLModel = ⟨M.frame.toLFrame, M.val, M.val_upper⟩ := rfl

/-- Frame projection of `WModel.toLModel`. -/
@[simp, grind =] lemma toLModel_frame : M.toLModel.frame = M.frame.toLFrame := rfl

/-- Valuation projection of `WModel.toLModel`. -/
@[simp, grind =] lemma toLModel_val : M.toLModel.val = M.val := rfl

/-- Underlying `Model` of `M.toLModel` coincides with `M.toModel`. -/
@[simp, grind =] lemma toLModel_toModel : M.toLModel.toModel = M.toModel := rfl

/-- Validity of a formula `φ` in a `W`-model `M`: `W ⊆ ⟦φ⟧_M`. -/
@[expose] def Valid (φ : Formula Pr) : Prop := M.frame.W ⊆ M.toModel.interp φ

/-- Definitional unfolding of `WModel.Valid`. -/
lemma valid_def (φ : Formula Pr) : M.Valid φ = (M.frame.W ⊆ M.toModel.interp φ) := rfl

/-- Characterization of validity in a `W`-model via satisfaction at all `w ∈ W`. -/
@[simp, grind =] lemma valid_iff (φ : Formula Pr) :
    M.Valid φ ↔ ∀ w ∈ M.frame.W, M.toModel.Satisfies w φ := Iff.rfl

end Validity
end WModel

/-- `□_L φ` is valid in a `W`-model `M` iff `φ` is valid in the induced `L`-model `M.toLModel`. -/
theorem wModel_valid_boxL_iff_toLModel_valid {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) (φ : Formula Pr) :
    M.Valid (.boxL φ) ↔ M.toLModel.Valid φ := by
  rw [WModel.valid_iff, LModel.valid_iff]
  constructor
  · intro h u ⟨w, hw, hwu⟩
    exact (M.toModel.satisfies_boxL w φ).mp (h w hw) u hwu
  · intro h w hw
    rw [M.toModel.satisfies_boxL]
    intro u hwu
    exact h u ⟨w, hw, hwu⟩

/-- Semantic deduction lemma for `□_L`: `□_L (φ → ψ)` is valid in a `W`-model `M` iff
`⟦φ⟧_M ⊆ ⟦ψ⟧_M`. -/
theorem wModel_valid_boxL_imp_iff {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) (φ ψ : Formula Pr) :
    M.Valid (.boxL (.imp φ ψ)) ↔ M.toModel.interp φ ⊆ M.toModel.interp ψ := by
  rw [wModel_valid_boxL_iff_toLModel_valid, M.toLModel.valid_imp_iff, M.toLModel_toModel]

/-- Negation behaves classically at any possible world `w`: `(M, w) ⊨ ¬φ ↔ (M, w) ⊭ φ`. -/
theorem isPossibleWorld_satisfies_neg_iff {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : BoundedModel S Pr) {w : S} (hw : M.frame.IsPossibleWorld w) (φ : Formula Pr) :
    M.toModel.Satisfies w (.neg φ) ↔ ¬ M.toModel.Satisfies w φ := by
  rw [Model.satisfies_neg]
  change ¬ M.toModel.Satisfies (M.frame.star w) φ ↔ ¬ M.toModel.Satisfies w φ
  rw [hw.1]

/-- Implication behaves classically at any possible world `w`:
`(M, w) ⊨ φ → ψ ↔ (M, w) ⊭ φ ∨ (M, w) ⊨ ψ`. -/
theorem isPossibleWorld_satisfies_imp_iff {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : BoundedModel S Pr) {w : S} (hw : M.frame.IsPossibleWorld w) (φ ψ : Formula Pr) :
    M.toModel.Satisfies w (.imp φ ψ) ↔ ¬ M.toModel.Satisfies w φ ∨ M.toModel.Satisfies w ψ := by
  rw [Model.satisfies_imp]
  constructor
  · intro h
    by_cases hφ : M.toModel.Satisfies w φ
    · exact Or.inr (h w w hw.2.1 hφ)
    · exact Or.inl hφ
  · intro h t u hrtu ht
    rcases h with hnφ | hψ
    · obtain rfl | htw := hw.2.2.2 hrtu
      · exact boundedModel_satisfies_top M ψ
      · rw [hw.1] at htw
        exact False.elim (hnφ (M.toModel.satisfies_mono htw ht))
    · obtain rfl | hwu := hw.2.2.1 hrtu
      · exact False.elim (boundedModel_not_satisfies_bot M φ ht)
      · exact M.toModel.satisfies_mono hwu hψ

/-- Negation behaves classically at every designated world `w ∈ M.frame.W` of a `W`-model `M`. -/
theorem WModel.satisfies_world_neg_iff {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) {w : S} (hw : w ∈ M.frame.W) (φ : Formula Pr) :
    M.toModel.Satisfies w (.neg φ) ↔ ¬ M.toModel.Satisfies w φ :=
  isPossibleWorld_satisfies_neg_iff M.toBoundedModel (M.frame.W_worlds w hw) φ

/-- Implication behaves classically at every designated world `w ∈ M.frame.W` of a `W`-model `M`. -/
theorem WModel.satisfies_world_imp_iff {S Pr : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) {w : S} (hw : w ∈ M.frame.W) (φ ψ : Formula Pr) :
    M.toModel.Satisfies w (.imp φ ψ) ↔ ¬ M.toModel.Satisfies w φ ∨ M.toModel.Satisfies w ψ :=
  isPossibleWorld_satisfies_imp_iff M.toBoundedModel (M.frame.W_worlds w hw) φ ψ

/-! ### C-Variants of Modular Frame Conditions -/

namespace WFrame

section Conditions
variable {S : Type*} [PartialOrder S] [BoundedOrder S] (F : WFrame S)

/-- Satisfaction of the C-variant of a modular frame condition `c` in a `W`-frame `F`,
interpreting `L` via `F.qlImage = Q_L(W)`. -/
@[expose] def SatisfiesCond (c : Condition) : Prop :=
  F.toFrame.SatisfiesCondWith F.qlImage c

/-- Definitional unfolding of `WFrame.SatisfiesCond`. -/
lemma satisfiesCond_def (c : Condition) :
    F.SatisfiesCond c = F.toFrame.SatisfiesCondWith F.qlImage c := rfl

/-- Characterization of `WFrame.SatisfiesCond` via the induced `L`-frame `F.toLFrame`. -/
@[simp, grind =] lemma satisfiesCond_iff_toLFrame (c : Condition) :
    F.SatisfiesCond c ↔ F.toLFrame.SatisfiesCond c := Iff.rfl

/-- Satisfaction of the C-variants of a set `C : Set Condition` of modular frame conditions. -/
@[expose] def SatisfiesConds (C : Set Condition) : Prop :=
  ∀ c ∈ C, F.SatisfiesCond c

/-- Definitional unfolding of `WFrame.SatisfiesConds`. -/
lemma satisfiesConds_def (C : Set Condition) :
    F.SatisfiesConds C = (∀ c ∈ C, F.SatisfiesCond c) := rfl

/-- Characterization of `WFrame.SatisfiesConds` via the induced `L`-frame `F.toLFrame`. -/
@[simp, grind =] lemma satisfiesConds_iff_toLFrame (C : Set Condition) :
    F.SatisfiesConds C ↔ F.toLFrame.SatisfiesConds C := Iff.rfl

end Conditions
end WFrame

end Papers.arxiv_2206_03109
