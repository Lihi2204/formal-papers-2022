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

public import Papers.arxiv_2206_03109.PlusConstruction

/-!
# Satisfaction and Condition Preservation Under the `M⁺` Model Extension

Extended valuation and `W`-model `plusWModel M` built from an `L`-model `M`, preservation of
formula satisfaction on embedded states, refutation of `□_L φ` when `φ` fails in `M`, preservation
of all seventeen modular frame conditions, and the existence theorem for `W`-model extensions.

## Main declarations

- `Papers.arxiv_2206_03109.PlusState.plusVal`, `Papers.arxiv_2206_03109.plusWModel`:
  extended valuation `V⁺(p) = V(p) ∪ {1}` and extended `W`-model `M⁺`.
- `Papers.arxiv_2206_03109.plusWModel_satisfies_of_iff`: satisfaction invariance on embedded
  states `PlusState.of s`.
- `Papers.arxiv_2206_03109.plusWModel_not_valid_boxL`: refutation of `□_L φ` in `M⁺` whenever
  `φ` is not valid in `M`.
- `Papers.arxiv_2206_03109.plusWFrame_satisfiesCond`: preservation of every modular frame
  condition `c` from `F` to its C-variant on `plusWFrame F`.
- `Papers.arxiv_2206_03109.exists_wModel_extension`: embedding any `L`-model for `C` into a
  strictly larger `W`-model for the C-variants of `C`.

## Source correspondence

Corresponds to Section 4 (`main.tex:381–390`) and the Technical Appendix (`main.tex:735–774`)
of `arXiv:2206.03109v1`:
- Claim A.1 (`main.tex:735–744`, `W`-model part): `PlusState.plusVal`, `plusWModel`.
- Claim A.2 (`main.tex:746–750`): `plusWModel_satisfies_of_iff`.
- Claim A.3 (`main.tex:752–773`): `plusWFrame_satisfiesCond`.
- Proposition 4.9 (`main.tex:381–390`): `plusWModel_not_valid_boxL`, `exists_wModel_extension`.
-/

public section

namespace Papers.arxiv_2206_03109

namespace PlusState

section Valuation
variable {S Pr : Type*} [PartialOrder S]

/-- Extended valuation `V⁺(p) = V(p) ∪ {one}` on `PlusState S`. -/
@[expose] def plusVal (M : LModel S Pr) (p : Pr) : Set (PlusState S) :=
  { a | a = .one ∨ ∃ s ∈ M.val p, a = .of s }

/-- Definitional unfolding of `PlusState.plusVal`. -/
lemma plusVal_def (M : LModel S Pr) (p : Pr) :
    plusVal M p = { a | a = .one ∨ ∃ s ∈ M.val p, a = .of s } := rfl

/-- Membership in `plusVal M p` on embedded states coincides with `M.val p`. -/
@[simp, grind =] lemma of_mem_plusVal (M : LModel S Pr) (p : Pr) (s : S) :
    PlusState.of s ∈ plusVal M p ↔ s ∈ M.val p := by
  simp [plusVal_def]

/-- `one` belongs to `plusVal M p`. -/
@[simp] lemma one_mem_plusVal (M : LModel S Pr) (p : Pr) :
    PlusState.one ∈ plusVal M p := by
  rw [plusVal_def M p]
  exact Or.inl rfl

/-- `zero` does not belong to `plusVal M p`. -/
@[simp] lemma not_zero_mem_plusVal (M : LModel S Pr) (p : Pr) :
    PlusState.zero ∉ plusVal M p := by
  rw [plusVal_def M p]
  simp

/-- `world` does not belong to `plusVal M p`. -/
@[simp] lemma not_world_mem_plusVal (M : LModel S Pr) (p : Pr) :
    PlusState.world ∉ plusVal M p := by
  rw [plusVal_def M p]
  simp

/-- `plusVal M p` is upward closed under `≤⁺`. -/
lemma isUpperSet_plusVal (M : LModel S Pr) (p : Pr) :
    IsUpperSet (plusVal M p) := by
  intro a b hab ha
  rcases ha with rfl | ⟨s, hs, rfl⟩
  · obtain rfl := (one_le_iff b).mp hab
    exact one_mem_plusVal M p
  · obtain ⟨t, rfl, hst⟩ | rfl := (of_le_iff s b).mp hab
    · exact (of_mem_plusVal M p t).mpr (M.val_upper p hst hs)
    · exact one_mem_plusVal M p

end Valuation
end PlusState

/-- Extended `W`-model `M⁺` over `PlusState S` built from an `L`-model `M`. -/
@[expose] def plusWModel {S Pr : Type*} [PartialOrder S] (M : LModel S Pr) :
    WModel (PlusState S) Pr where
  frame := plusWFrame M.frame
  val := PlusState.plusVal M
  val_upper := PlusState.isUpperSet_plusVal M
  val_bot := PlusState.not_zero_mem_plusVal M
  val_top := PlusState.one_mem_plusVal M

section PlusWModelAPI
variable {S Pr : Type*} [PartialOrder S] (M : LModel S Pr)

/-- Definitional unfolding of `plusWModel`. -/
lemma plusWModel_def :
    plusWModel M =
      { frame := plusWFrame M.frame
        val := PlusState.plusVal M
        val_upper := PlusState.isUpperSet_plusVal M
        val_bot := PlusState.not_zero_mem_plusVal M
        val_top := PlusState.one_mem_plusVal M } := rfl

/-- Frame projection of `plusWModel M`. -/
@[simp, grind =] lemma plusWModel_frame : (plusWModel M).frame = plusWFrame M.frame := rfl

/-- Valuation projection of `plusWModel M`. -/
@[simp, grind =] lemma plusWModel_val : (plusWModel M).val = PlusState.plusVal M := rfl

end PlusWModelAPI

/-- Satisfaction at an embedded state `PlusState.of s` in `plusWModel M` coincides with satisfaction
at `s` in `M`. -/
@[simp, grind =] theorem plusWModel_satisfies_of_iff {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (s : S) (φ : Formula Pr) :
    (plusWModel M).toModel.Satisfies (.of s) φ ↔ M.toModel.Satisfies s φ := by
  induction φ generalizing s with
  | var p =>
    rw [Model.satisfies_var, Model.satisfies_var, (plusWModel M).toModel_val, plusWModel_val,
      M.toModel_val, PlusState.of_mem_plusVal]
  | and φ ψ ihφ ihψ =>
    rw [Model.satisfies_and, Model.satisfies_and, ihφ s, ihψ s]
  | or φ ψ ihφ ihψ =>
    rw [Model.satisfies_or, Model.satisfies_or, ihφ s, ihψ s]
  | neg φ ihφ =>
    rw [Model.satisfies_neg, Model.satisfies_neg]
    change ¬ (plusWModel M).toModel.Satisfies ((plusWModel M).frame.star (.of s)) φ ↔
      ¬ M.toModel.Satisfies (M.frame.star s) φ
    rw [plusWModel_frame, plusWFrame_star, PlusState.plusStar_of, ihφ (M.frame.star s)]
  | imp φ ψ ihφ ihψ =>
    rw [Model.satisfies_imp, Model.satisfies_imp]
    constructor
    · intro h t u hrtu ht
      have hr : (plusWModel M).frame.R (.of s) (.of t) (.of u) := hrtu
      exact (ihψ u).mp (h (.of t) (.of u) hr ((ihφ t).mpr ht))
    · intro h a b hr ha
      rw [(plusWModel M).toModel_frame, plusWModel_frame, plusWFrame_R] at hr
      obtain rfl | rfl | ⟨t, u, rfl, rfl, hstu⟩ := PlusState.of_plusR_cases hr
      · exact False.elim (boundedModel_not_satisfies_bot (plusWModel M).toBoundedModel φ ha)
      · exact boundedModel_satisfies_top (plusWModel M).toBoundedModel ψ
      · exact (ihψ u).mpr (h t u hstu ((ihφ t).mp ha))
  | box φ ihφ =>
    rw [Model.satisfies_box, Model.satisfies_box]
    constructor
    · intro h t hqt
      have hq : (plusWModel M).frame.Q (.of s) (.of t) := hqt
      exact (ihφ t).mp (h (.of t) hq)
    · intro h a hq
      rw [(plusWModel M).toModel_frame, plusWModel_frame, plusWFrame_Q] at hq
      obtain rfl | ⟨t, rfl, hqt⟩ := PlusState.of_plusQ_cases hq
      · exact boundedModel_satisfies_top (plusWModel M).toBoundedModel φ
      · exact (ihφ t).mpr (h t hqt)
  | boxL φ ihφ =>
    rw [Model.satisfies_boxL, Model.satisfies_boxL]
    constructor
    · intro h t hqt
      have hq : (plusWModel M).frame.QL (.of s) (.of t) := hqt
      exact (ihφ t).mp (h (.of t) hq)
    · intro h a hq
      rw [(plusWModel M).toModel_frame, plusWModel_frame, plusWFrame_QL] at hq
      cases a <;>
        first
          | exact False.elim hq
          | exact boundedModel_satisfies_top (plusWModel M).toBoundedModel φ
          | exact (ihφ _).mpr (h _ hq)

/-- If `φ` is not valid in an `L`-model `M`, then `□_L φ` is not valid in `plusWModel M`. -/
theorem plusWModel_not_valid_boxL {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) {φ : Formula Pr} (h : ¬ M.Valid φ) :
    ¬ (plusWModel M).Valid (.boxL φ) := by
  rw [LModel.valid_iff] at h
  push Not at h
  obtain ⟨s, hsL, hns⟩ := h
  intro hvalid
  rw [WModel.valid_iff] at hvalid
  have hw : (plusWModel M).toModel.Satisfies .world (.boxL φ) := hvalid .world rfl
  rw [Model.satisfies_boxL] at hw
  have hql : (plusWModel M).frame.QL .world (.of s) := hsL
  exact hns ((plusWModel_satisfies_of_iff M s φ).mp (hw (.of s) hql))

section ConditionPreservation
variable {S : Type*} [PartialOrder S]

private lemma plusWFrame_quad_aux (F : LFrame S)
    (P : PlusState S → PlusState S → PlusState S → PlusState S → Prop)
    {a b c d x : PlusState S}
    (h1 : PlusState.plusR F.toFrame a b x) (h2 : PlusState.plusR F.toFrame x c d)
    (h0a : ∀ b c d, P .zero b c d) (h0b : ∀ a c d, P a .zero c d)
    (h0c : ∀ a b d, P a b .zero d) (h1d : ∀ a b c, P a b c .one)
    (hw : P .world .world .world .world)
    (hof : ∀ {s t u v x}, F.R s t x → F.R x u v → P (.of s) (.of t) (.of u) (.of v)) :
    P a b c d := by
  rcases PlusState.plusR_chain_cases h1 h2 with
    rfl | rfl | rfl | rfl | ⟨rfl, rfl, rfl, rfl⟩ | ⟨s, t, u, v, x', rfl, rfl, rfl, rfl, hst, huv⟩
  · exact h0a _ _ _
  · exact h0b _ _ _
  · exact h0c _ _ _
  · exact h1d _ _ _
  · exact hw
  · exact hof hst huv

private lemma plusWFrame_condB (F : LFrame S)
    (hc : ∀ {s t u v x}, F.R s t x → F.R x u v → ∃ y, F.R s y v ∧ F.R t u y) :
    ∀ {a b c d x : PlusState S},
      PlusState.plusR F.toFrame a b x → PlusState.plusR F.toFrame x c d →
      ∃ y, PlusState.plusR F.toFrame a y d ∧ PlusState.plusR F.toFrame b c y :=
  fun h1 h2 => plusWFrame_quad_aux F
    (fun a b c d => ∃ y, PlusState.plusR F.toFrame a y d ∧ PlusState.plusR F.toFrame b c y) h1 h2
    (fun _ _ _ => ⟨.one, PlusState.plusR_zero_left _ _ _, PlusState.plusR_one_right _ _ _⟩)
    (fun _ _ _ => ⟨.zero, PlusState.plusR_zero_mid _ _ _, PlusState.plusR_zero_left _ _ _⟩)
    (fun _ _ _ => ⟨.zero, PlusState.plusR_zero_mid _ _ _, PlusState.plusR_zero_mid _ _ _⟩)
    (fun _ _ _ => ⟨.one, PlusState.plusR_one_right _ _ _, PlusState.plusR_one_right _ _ _⟩)
    ⟨.world, PlusState.plusR_world _, PlusState.plusR_world _⟩
    (fun hst huv => let ⟨y, hy1, hy2⟩ := hc hst huv; ⟨.of y, hy1, hy2⟩)

private lemma plusWFrame_condCB (F : LFrame S)
    (hc : ∀ {s t u v x}, F.R s t x → F.R x u v → ∃ y, F.R t y v ∧ F.R s u y) :
    ∀ {a b c d x : PlusState S},
      PlusState.plusR F.toFrame a b x → PlusState.plusR F.toFrame x c d →
      ∃ y, PlusState.plusR F.toFrame b y d ∧ PlusState.plusR F.toFrame a c y :=
  fun h1 h2 => plusWFrame_quad_aux F
    (fun a b c d => ∃ y, PlusState.plusR F.toFrame b y d ∧ PlusState.plusR F.toFrame a c y) h1 h2
    (fun _ _ _ => ⟨.zero, PlusState.plusR_zero_mid _ _ _, PlusState.plusR_zero_left _ _ _⟩)
    (fun _ _ _ => ⟨.one, PlusState.plusR_zero_left _ _ _, PlusState.plusR_one_right _ _ _⟩)
    (fun _ _ _ => ⟨.zero, PlusState.plusR_zero_mid _ _ _, PlusState.plusR_zero_mid _ _ _⟩)
    (fun _ _ _ => ⟨.one, PlusState.plusR_one_right _ _ _, PlusState.plusR_one_right _ _ _⟩)
    ⟨.world, PlusState.plusR_world _, PlusState.plusR_world _⟩
    (fun hst huv => let ⟨y, hy1, hy2⟩ := hc hst huv; ⟨.of y, hy1, hy2⟩)

private lemma plusWFrame_condC (F : LFrame S)
    (hc : ∀ {s t u v x}, F.R s t x → F.R x u v → ∃ y, F.R s u y ∧ F.R y t v) :
    ∀ {a b c d x : PlusState S},
      PlusState.plusR F.toFrame a b x → PlusState.plusR F.toFrame x c d →
      ∃ y, PlusState.plusR F.toFrame a c y ∧ PlusState.plusR F.toFrame y b d :=
  fun h1 h2 => plusWFrame_quad_aux F
    (fun a b c d => ∃ y, PlusState.plusR F.toFrame a c y ∧ PlusState.plusR F.toFrame y b d) h1 h2
    (fun _ _ _ => ⟨.zero, PlusState.plusR_zero_left _ _ _, PlusState.plusR_zero_left _ _ _⟩)
    (fun _ _ _ => ⟨.one, PlusState.plusR_one_right _ _ _, PlusState.plusR_zero_mid _ _ _⟩)
    (fun _ _ _ => ⟨.zero, PlusState.plusR_zero_mid _ _ _, PlusState.plusR_zero_left _ _ _⟩)
    (fun _ _ _ => ⟨.one, PlusState.plusR_one_right _ _ _, PlusState.plusR_one_right _ _ _⟩)
    ⟨.world, PlusState.plusR_world _, PlusState.plusR_world _⟩
    (fun hst huv => let ⟨y, hy1, hy2⟩ := hc hst huv; ⟨.of y, hy1, hy2⟩)

private lemma plusWFrame_condBoxK (F : LFrame S)
    (hc : ∀ {s t u x}, F.R s t x → F.Q x u → ∃ y z, F.Q t y ∧ F.Q s z ∧ F.R z y u) :
    ∀ {a b c x : PlusState S},
      PlusState.plusR F.toFrame a b x → PlusState.plusQ F.toFrame x c →
      ∃ y z, PlusState.plusQ F.toFrame b y ∧ PlusState.plusQ F.toFrame a z ∧
        PlusState.plusR F.toFrame z y c := by
  intro a b c x h1 h2
  cases x with
  | zero =>
    rcases PlusState.plusR_zero_cases h1 with rfl | rfl
    · exact ⟨.one, .zero, by simp, by simp, by simp⟩
    · exact ⟨.zero, .one, by simp, by simp, by simp⟩
  | one =>
    obtain rfl := PlusState.one_plusQ_cases h2
    exact ⟨.one, .one, by simp, by simp, by simp⟩
  | world =>
    rcases PlusState.plusR_world_cases h1 with rfl | rfl | ⟨rfl, rfl⟩
    · exact ⟨.one, .zero, by simp, by simp, by simp⟩
    · exact ⟨.zero, .one, by simp, by simp, by simp⟩
    · rcases PlusState.world_plusQ_cases h2 with rfl | rfl
      · exact ⟨.world, .world, by simp, by simp, by simp⟩
      · exact ⟨.one, .one, by simp, by simp, by simp⟩
  | of x' =>
    rcases PlusState.plusR_of_cases h1 with rfl | rfl | ⟨s, t, rfl, rfl, hst⟩
    · exact ⟨.one, .zero, by simp, by simp, by simp⟩
    · exact ⟨.zero, .one, by simp, by simp, by simp⟩
    · rcases PlusState.of_plusQ_cases h2 with rfl | ⟨u, rfl, hxu⟩
      · exact ⟨.one, .one, by simp, by simp, by simp⟩
      · obtain ⟨y, z, hy, hz, hr⟩ := hc hst hxu
        exact ⟨.of y, .of z, hy, hz, hr⟩

private lemma plusWFrame_condBox5 (F : LFrame S)
    (hc : ∀ {s t u}, F.Q (F.star s) u → F.Q s t → F.Q (F.star t) u) :
    ∀ {a b c : PlusState S},
      PlusState.plusQ F.toFrame (PlusState.plusStar F.toFrame a) c →
      PlusState.plusQ F.toFrame a b →
      PlusState.plusQ F.toFrame (PlusState.plusStar F.toFrame b) c := by
  intro a b c h1 h2
  cases b with
  | one => exact PlusState.plusQ_zero_left F.toFrame c
  | zero =>
    obtain rfl := PlusState.plusQ_zero_right h2
    obtain rfl := PlusState.one_plusQ_cases h1
    exact PlusState.plusQ_one_right F.toFrame _
  | world =>
    obtain rfl | rfl := PlusState.plusQ_world_right h2
    · obtain rfl := PlusState.one_plusQ_cases h1
      exact PlusState.plusQ_one_right F.toFrame _
    · obtain rfl | rfl := PlusState.world_plusQ_cases h1
      · exact PlusState.plusQ_world F.toFrame
      · exact PlusState.plusQ_one_right F.toFrame _
  | of t =>
    obtain rfl | ⟨s, rfl, hst⟩ := PlusState.plusQ_of_cases h2
    · obtain rfl := PlusState.one_plusQ_cases h1
      exact PlusState.plusQ_one_right F.toFrame _
    · obtain rfl | ⟨u, rfl, hsu⟩ := PlusState.of_plusQ_cases h1
      · exact PlusState.plusQ_one_right F.toFrame _
      · exact hc hsu hst

/-- Every modular frame condition satisfied by an `L`-frame `F` has its C-variant satisfied
by `plusWFrame F`. -/
theorem plusWFrame_satisfiesCond (F : LFrame S) (c : Condition) (hc : F.SatisfiesCond c) :
    (plusWFrame F).SatisfiesCond c := by
  rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
  rw [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def] at hc
  cases c with
  | condDN => intro a; cases a <;> first | rfl | exact congrArg PlusState.of (hc _)
  | condCp =>
    intro a b c hr
    cases a <;> cases b <;> cases c <;> simp only [plusWFrame_R, plusWFrame_star,
      PlusState.plusR_def, PlusState.plusStar_def] at hr ⊢
    exact hc hr
  | condWB =>
    intro a b c hr
    cases a <;> cases b <;> cases c <;> simp only [plusWFrame_R, PlusState.plusR_def] at hr ⊢
    all_goals first
      | exact ⟨.zero, trivial, trivial⟩
      | exact ⟨.one, trivial, trivial⟩
      | exact ⟨.world, trivial, trivial⟩
      | (obtain ⟨x, hx1, hx2⟩ := hc hr; exact ⟨.of x, hx1, hx2⟩)
  | condX =>
    intro a ha
    rw [mem_plusWFrame_qlImage_iff] at ha
    cases a with
    | zero => exact False.elim ha
    | one => exact le_top
    | world => exact le_rfl
    | of s => exact hc ha
  | condRd => intro a; cases a <;> first | trivial | exact hc _
  | condB => exact plusWFrame_condB F hc
  | condCB => exact plusWFrame_condCB F hc
  | condW =>
    intro a b c hr
    cases a <;> cases b <;> cases c <;> simp only [plusWFrame_R, PlusState.plusR_def] at hr ⊢
    all_goals first
      | exact ⟨.zero, trivial, trivial⟩
      | exact ⟨.one, trivial, trivial⟩
      | exact ⟨.world, trivial, trivial⟩
      | (obtain ⟨x, hx1, hx2⟩ := hc hr; exact ⟨.of x, hx1, hx2⟩)
  | condC => exact plusWFrame_condC F hc
  | condM =>
    intro a b c hr
    cases a <;> cases b <;> cases c <;> simp only [plusWFrame_R, PlusState.plusR_def] at hr ⊢
    all_goals first
      | exact Or.inl bot_le
      | exact Or.inr bot_le
      | exact Or.inl le_top
      | exact Or.inl le_rfl
      | exact hc hr
  | condER =>
    intro a
    cases a with
    | of s =>
      obtain ⟨x, hxL, hrx⟩ := hc s
      exact ⟨.of x, (mem_plusWFrame_qlImage_iff F (.of x)).mpr hxL, hrx⟩
    | world => exact ⟨.world, (mem_plusWFrame_qlImage_iff F .world).mpr trivial, trivial⟩
    | zero => exact ⟨.world, (mem_plusWFrame_qlImage_iff F .world).mpr trivial, trivial⟩
    | one => exact ⟨.world, (mem_plusWFrame_qlImage_iff F .world).mpr trivial, trivial⟩
  | condNec =>
    intro x a hx hq
    rw [mem_plusWFrame_qlImage_iff] at hx ⊢
    cases a with
    | one => trivial
    | zero =>
      cases x <;> simp only [plusWFrame_Q, PlusState.plusQ_def] at hq
      exact False.elim hx
    | world => trivial
    | of t =>
      cases x <;> first | exact False.elim hx | exact False.elim hq | exact hc hx hq
  | condBoxK => exact plusWFrame_condBoxK F hc
  | condBoxT => intro a; cases a <;> first | trivial | exact hc _
  | condBoxD =>
    intro a
    cases a with
    | of s => obtain ⟨x, hx1, hx2⟩ := hc s; exact ⟨.of x, hx1, hx2⟩
    | world => exact ⟨.world, trivial, trivial⟩
    | zero => exact ⟨.one, trivial, trivial⟩
    | one => exact ⟨.zero, trivial, trivial⟩
  | condBox4 =>
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp only [plusWFrame_Q, PlusState.plusQ_def] at h1 h2 ⊢
    exact hc h1 h2
  | condBox5 => exact plusWFrame_condBox5 F hc

end ConditionPreservation

/-- For every `L`-model `M` satisfying a set `C` of modular frame conditions, `plusWModel M` is a
`W`-model over `PlusState S` strictly extending `S` via `PlusState.of`, satisfying the C-variants
of `C`, preserving satisfaction at all original states, and refuting `□_L φ` whenever `φ` is not
valid in `M`. -/
theorem exists_wModel_extension {S Pr : Type*} [PartialOrder S]
    (C : Set Condition) (M : LModel S Pr) (hC : M.frame.SatisfiesConds C) :
    ∃ M' : WModel (PlusState S) Pr,
      Function.Injective (PlusState.of : S → PlusState S) ∧
      Set.range (PlusState.of : S → PlusState S) ⊂ Set.univ ∧
      M'.frame.SatisfiesConds C ∧
      (∀ s φ, M.toModel.Satisfies s φ ↔ M'.toModel.Satisfies (.of s) φ) ∧
      (∀ φ, ¬ M.Valid φ → ¬ M'.Valid (.boxL φ)) := by
  refine ⟨plusWModel M, PlusState.of_injective S, PlusState.range_of_ssubset_univ S, ?_, ?_, ?_⟩
  · intro c hc
    exact plusWFrame_satisfiesCond M.frame c (hC c hc)
  · intro s φ
    exact (plusWModel_satisfies_of_iff M s φ).symm
  · intro φ hnot
    exact plusWModel_not_valid_boxL M hnot

end Papers.arxiv_2206_03109
