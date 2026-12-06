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

public import Papers.arxiv_2206_03109.RelevantHilbert

/-!
# Substitution Models, Soundness of `HilbertL`, and `(□D)` / Non-Omniscience Models

Substitution models for `Model` and `LModel`, soundness of `HilbertL C` over `L`-frames,
soundness and counterexample analysis of the `(□D)` axiom `□¬p → ¬□p`, and concrete `L`-models
witnessing non-omniscience (failure of `□(p ∧ ¬p) → □q`, failure of `(Nec)` in `BM.C`, and failure
of implicational regularity `(IR)` `□(p → q) → (□¬q → □¬p)` even under `(Cp)`).

## Main declarations

- `Papers.arxiv_2206_03109.Model.substModel`, `Papers.arxiv_2206_03109.LModel.substModel`:
  valuation pullbacks along uniform substitutions `σ : Pr → Formula Pr`.
- `Papers.arxiv_2206_03109.isBaseAxiomL_sound`, `Papers.arxiv_2206_03109.condAxiom_sound`,
  `Papers.arxiv_2206_03109.hilbertL_sound`: soundness of base axioms, modular axioms, and
  `HilbertL C` over `L`-frames.
- `Papers.arxiv_2206_03109.hilbertL_sound_boxDPaper`,
  `Papers.arxiv_2206_03109.not_valid_boxDPaperAxiom`: conditional soundness of `□¬p → ¬□p` under
  `s ≤ s**` and counterexample on `condBoxD` alone.
- `Papers.arxiv_2206_03109.not_valid_contradiction_explosion`,
  `Papers.arxiv_2206_03109.not_valid_contradiction_explosion_all`,
  `Papers.arxiv_2206_03109.not_hilbertL_contradiction_explosion`,
  `Papers.arxiv_2206_03109.not_valid_nec_bmC`,
  `Papers.arxiv_2206_03109.not_valid_nec_all`,
  `Papers.arxiv_2206_03109.not_hilbertL_nec`,
  `Papers.arxiv_2206_03109.not_hilbertL_imp_weakening_rmC`,
  `Papers.arxiv_2206_03109.not_hilbertL_imp_weakening`,
  `Papers.arxiv_2206_03109.not_valid_ir_cp`: concrete `L`-models establishing failure of
  explosion under `□` (for `RM.C` and across all 17 modular conditions), failure of `(Nec)`
  (for `RM.C` and whenever `.condNec ∉ C`), failure of `p → (q → p)` across all modular
  conditions, and failure of `(IR)` under `(Cp)`.

## Source correspondence

Corresponds to Section 2 (`main.tex:245–250`, soundness), Section 3 (`main.tex:255–267`), and
Footnote 4 (`main.tex:414`) of `arXiv:2206.03109v1`:
- Theorem 2.8 (`main.tex:245–250`, soundness): `hilbertL_sound`.
- Figure 1 (`main.tex:230`) & Footnote 4 (`main.tex:414`): `hilbertL_sound_boxDPaper`,
  `not_valid_boxDPaperAxiom`.
- Section 3 (`main.tex:257–267`): `not_valid_contradiction_explosion`, `not_valid_nec_bmC`,
  `not_valid_nec_all`, `not_hilbertL_nec`, `not_hilbertL_imp_weakening_rmC`, `not_valid_ir_cp`.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### Substitution Models -/

section SubstModel

variable {Pr : Type u}

/-- Model induced by pulling back a valuation along a uniform substitution `σ : Pr → Formula Pr`. -/
def Model.substModel {S : Type*} [PartialOrder S] (M : Model S Pr)
    (σ : Pr → Formula Pr) : Model S Pr where
  frame := M.frame
  val p := M.interp (σ p)
  val_upper p := M.isUpperSet_interp (σ p)

/-- Definitional unfolding of `Model.substModel`. -/
lemma Model.substModel_def {S : Type*} [PartialOrder S] (M : Model S Pr) (σ : Pr → Formula Pr) :
    M.substModel σ =
      ⟨M.frame, fun p => M.interp (σ p), fun p => M.isUpperSet_interp (σ p)⟩ := by rfl

/-- Frame projection of `Model.substModel`. -/
@[simp, grind =] lemma Model.substModel_frame {S : Type*} [PartialOrder S] (M : Model S Pr)
    (σ : Pr → Formula Pr) : (M.substModel σ).frame = M.frame := by rfl

/-- Valuation projection of `Model.substModel`. -/
@[simp, grind =] lemma Model.substModel_val {S : Type*} [PartialOrder S] (M : Model S Pr)
    (σ : Pr → Formula Pr) (p : Pr) : (M.substModel σ).val p = M.interp (σ p) := by rfl

/-- Semantic substitution lemma: `⟦φ⟧_{M[σ]} = ⟦φ[σ]⟧_M`. -/
@[simp, grind =] theorem Model.interp_substModel {S : Type*} [PartialOrder S] (M : Model S Pr)
    (σ : Pr → Formula Pr) (φ : Formula Pr) :
    (M.substModel σ).interp φ = M.interp (φ.subst σ) := by
  induction φ <;> simp [*]

/-- Semantic substitution lemma for satisfaction: `(M[σ], s) ⊨ φ ↔ (M, s) ⊨ φ[σ]`. -/
@[simp, grind =] theorem Model.satisfies_substModel {S : Type*} [PartialOrder S] (M : Model S Pr)
    (σ : Pr → Formula Pr) (s : S) (φ : Formula Pr) :
    (M.substModel σ).Satisfies s φ ↔ M.Satisfies s (φ.subst σ) := by
  rw [Model.satisfies_def, Model.satisfies_def, Model.interp_substModel]

/-- `L`-model induced by pulling back a valuation along `σ : Pr → Formula Pr`. -/
def LModel.substModel {S : Type*} [PartialOrder S] (M : LModel S Pr)
    (σ : Pr → Formula Pr) : LModel S Pr where
  frame := M.frame
  val p := M.toModel.interp (σ p)
  val_upper p := M.toModel.isUpperSet_interp (σ p)

/-- Definitional unfolding of `LModel.substModel`. -/
lemma LModel.substModel_def {S : Type*} [PartialOrder S] (M : LModel S Pr) (σ : Pr → Formula Pr) :
    M.substModel σ = ⟨M.frame, fun p => M.toModel.interp (σ p),
      fun p => M.toModel.isUpperSet_interp (σ p)⟩ := by rfl

/-- Frame projection of `LModel.substModel`. -/
@[simp, grind =] lemma LModel.substModel_frame {S : Type*} [PartialOrder S] (M : LModel S Pr)
    (σ : Pr → Formula Pr) : (M.substModel σ).frame = M.frame := by rfl

/-- Valuation projection of `LModel.substModel`. -/
@[simp, grind =] lemma LModel.substModel_val {S : Type*} [PartialOrder S] (M : LModel S Pr)
    (σ : Pr → Formula Pr) (p : Pr) :
    (M.substModel σ).val p = M.toModel.interp (σ p) := by rfl

/-- Underlying `Model` projection of `LModel.substModel`. -/
@[simp, grind =] lemma LModel.substModel_toModel {S : Type*} [PartialOrder S] (M : LModel S Pr)
    (σ : Pr → Formula Pr) : (M.substModel σ).toModel = M.toModel.substModel σ := by rfl

/-- Semantic substitution lemma for validity in `L`-models: `M[σ] ⊨ φ ↔ M ⊨ φ[σ]`. -/
theorem LModel.valid_substModel {S : Type*} [PartialOrder S] (M : LModel S Pr)
    (σ : Pr → Formula Pr) (φ : Formula Pr) :
    (M.substModel σ).Valid φ ↔ M.Valid (φ.subst σ) := by
  simp [LModel.valid_iff]

/-- Validity of `φ → ψ` in an `L`-model `M` is equivalent to universal satisfaction preservation. -/
lemma LModel.valid_imp_iff_satisfies {S : Type*} [PartialOrder S]
    (M : LModel S Pr) (φ ψ : Formula Pr) :
    M.Valid (.imp φ ψ) ↔ ∀ s, M.toModel.Satisfies s φ → M.toModel.Satisfies s ψ :=
  M.valid_imp_iff φ ψ

end SubstModel

/-! ### Soundness of `HilbertL` and Analysis of `(□D)` -/

section Soundness

variable {Pr : Type u} [Infinite Pr]

/-- Soundness of every base axiom of `BM.C` on any `L`-model. -/
lemma isBaseAxiomL_sound {φ : Formula Pr} (hax : IsBaseAxiomL φ)
    {S : Type*} [PartialOrder S] (M : LModel S Pr) : M.Valid φ := by
  rcases hax with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h, LModel.valid_imp_iff_satisfies] <;> intro s hs
  · exact hs
  · simp only [Model.satisfies_neg, Model.satisfies_and, Model.satisfies_or] at hs ⊢
    exact not_and_or.mp hs
  · simp only [Model.satisfies_and, Model.satisfies_neg, Model.satisfies_or, not_or] at hs ⊢
    exact hs
  · exact hs.1
  · exact hs.2
  · exact Or.inl hs
  · exact Or.inr hs
  · simp only [Model.satisfies_and, Model.satisfies_imp] at hs ⊢
    exact fun t u hrtu ht => ⟨hs.1 t u hrtu ht, hs.2 t u hrtu ht⟩
  · simp only [Model.satisfies_and, Model.satisfies_imp, Model.satisfies_or] at hs ⊢
    exact fun t u hrtu ht => ht.elim (hs.1 t u hrtu) (hs.2 t u hrtu)
  · simp only [Model.satisfies_and, Model.satisfies_or] at hs ⊢
    exact hs.2.elim (fun hq => Or.inl ⟨hs.1, hq⟩) (fun hr => Or.inr ⟨hs.1, hr⟩)
  · simp only [Model.satisfies_and, Model.satisfies_box] at hs ⊢
    exact fun t hq => ⟨hs.1 t hq, hs.2 t hq⟩
  · simp only [Model.satisfies_and, Model.satisfies_boxL] at hs ⊢
    exact fun t hq => ⟨hs.1 t hq, hs.2 t hq⟩

omit [Infinite Pr] in
private lemma valid_imp_of_some {S : Type*} [PartialOrder S] (M : LModel S Pr)
    {a b φ : Formula Pr} (h : some (.imp a b) = some φ)
    (hs : ∀ s, M.toModel.Satisfies s a → M.toModel.Satisfies s b) : M.Valid φ := by
  cases h; exact (M.valid_imp_iff_satisfies a b).mpr hs

/-- Soundness of every `condAxiom c = some φ` on any `L`-model whose `L`-frame satisfies `c`. -/
lemma condAxiom_sound {c : Condition} {φ : Formula Pr}
    (hax : condAxiom (Pr := Pr) c = some φ) {S : Type*} [PartialOrder S]
    (F : LFrame S) (hFc : F.SatisfiesCond c) (M : LModel S Pr) (hMF : M.frame = F) :
    M.Valid φ := by
  rcases M with ⟨F', V, hV⟩; cases hMF
  have hFc' : Frame.SatisfiesCondWith F'.toFrame F'.L c := hFc
  rw [condAxiom_def] at hax
  cases c
  · injection hax with hφ; subst hφ
    refine Set.subset_inter
      ((LModel.valid_imp_iff_satisfies _ _ _).mpr ?_)
      ((LModel.valid_imp_iff_satisfies _ _ _).mpr ?_) <;>
      intro s hs
    · simp only [Model.satisfies_neg, LModel.toModel_frame, hFc' s, not_not]; exact hs
    · simp only [Model.satisfies_neg, LModel.toModel_frame, hFc' s, not_not] at hs; exact hs
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_imp, Model.satisfies_neg, LModel.toModel_frame] at hs ⊢
    exact fun t u hrtu hnt hu => hnt (hs (F'.star u) (F'.star t) (hFc' hrtu) hu)
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_and, Model.satisfies_imp, LModel.toModel_frame] at hs ⊢
    intro t u hrtu ht; obtain ⟨x, hrxu, hrtx⟩ := hFc' hrtu
    exact hs.2 x u hrxu (hs.1 t x hrtx ht)
  · injection hax with hφ; subst hφ; rw [LModel.valid_iff]; intro s hsL
    by_cases hp : ({ frame := F'.toFrame, val := V, val_upper := hV } : Model S Pr).Satisfies
        s (.var pVar0)
    · exact Or.inl hp
    · exact Or.inr (fun hstar => hp (Model.satisfies_mono _ (hFc' hsL) hstar))
  · refine valid_imp_of_some _ hax fun s hs hstar => ?_
    simp only [Model.satisfies_imp, Model.satisfies_neg, LModel.toModel_frame] at hs
    exact hs (F'.star s) s (hFc' s) hstar hstar
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_imp, LModel.toModel_frame] at hs ⊢
    intro t x hrstx ht u v hrxuv hu; obtain ⟨y, hrsyv, hrtuy⟩ := hFc' hrstx hrxuv
    exact hs y v hrsyv (ht u y hrtuy hu)
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_imp, LModel.toModel_frame] at hs ⊢
    intro t x hrstx ht u v hrxuv hu; obtain ⟨y, hrtyv, hrsuy⟩ := hFc' hrstx hrxuv
    exact ht y v hrtyv (hs u y hrsuy hu)
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_imp, LModel.toModel_frame] at hs ⊢
    intro t u hrtu ht; obtain ⟨x, hrstx, hrxtu⟩ := hFc' hrtu
    exact hs t x hrstx ht t u hrxtu ht
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_imp, LModel.toModel_frame] at hs ⊢
    intro t x hrstx ht u v hrxuv hu; obtain ⟨y, hrsuy, hrytv⟩ := hFc' hrstx hrxuv
    exact hs u y hrsuy hu t v hrytv ht
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_imp, LModel.toModel_frame, LModel.toModel_val,
      Model.satisfies_var] at hs ⊢
    intro t u hrtu ht
    exact (hFc' hrtu).elim (fun hsu => hV pVar0 hsu hs) (fun htu => hV pVar0 htu ht)
  · cases hax
  · cases hax
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_box, Model.satisfies_imp, LModel.toModel_frame] at hs ⊢
    intro t x hrstx ht u hqxu; obtain ⟨y, z, hqty, hqsz, hrzyu⟩ := hFc' hrstx hqxu
    exact hs z hqsz y u hrzyu (ht y hqty)
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_box, LModel.toModel_frame] at hs
    exact hs s (hFc' s)
  · refine valid_imp_of_some _ hax fun s hs h => ?_
    simp only [Model.satisfies_box, LModel.toModel_frame] at hs h
    obtain ⟨x, hqsx, hqssx⟩ := hFc' s
    exact h x hqssx (hs (F'.star x) hqsx)
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_box, LModel.toModel_frame] at hs ⊢
    exact fun t hqst u hqtu => hs u (hFc' hqst hqtu)
  · refine valid_imp_of_some _ hax fun s hs => ?_
    simp only [Model.satisfies_box, Model.satisfies_neg, LModel.toModel_frame] at hs ⊢
    exact fun t hqst ht => hs (fun u hqsu => ht u (hFc' hqsu hqst))

private lemma hilbertL_sound_aux {C : Set Condition} {S : Type*} [PartialOrder S]
    {F : LFrame S} (hFC : F.SatisfiesConds C) :
    ∀ {φ : Formula Pr}, HilbertL C φ → ∀ {M : LModel S Pr}, M.frame = F → M.Valid φ := by
  intro φ h
  induction h with
  | base hax => intro M _; exact isBaseAxiomL_sound hax M
  | cond hc hax => intro M hMF; exact condAxiom_sound hax F (hFC _ hc) M hMF
  | us σ _ ih => intro M hMF; exact (M.valid_substModel σ _).mp (ih hMF)
  | mp _ _ ih1 ih2 =>
    intro M hMF
    exact Set.Subset.trans (ih2 hMF) ((M.valid_imp_iff _ _).mp (ih1 hMF))
  | adj _ _ ih1 ih2 => intro M hMF; exact Set.subset_inter (ih1 hMF) (ih2 hMF)
  | aff _ _ ih1 ih2 =>
    intro M hMF
    have h1 := (M.valid_imp_iff _ _).mp (ih1 hMF)
    have h2 := (M.valid_imp_iff _ _).mp (ih2 hMF)
    rw [LModel.valid_imp_iff_satisfies]; intro s hs
    simp only [Model.satisfies_imp] at hs ⊢
    exact fun t u hrtu ht => h2 (hs t u hrtu (h1 ht))
  | con _ ih =>
    intro M hMF; have h1 := (M.valid_imp_iff _ _).mp (ih hMF)
    rw [LModel.valid_imp_iff_satisfies]; exact fun s hs hphi => hs (h1 hphi)
  | boxLMon _ ih =>
    intro M hMF; have h1 := (M.valid_imp_iff _ _).mp (ih hMF)
    rw [LModel.valid_imp_iff_satisfies]; exact fun s hs t hq => h1 (hs t hq)
  | boxMon _ ih =>
    intro M hMF; have h1 := (M.valid_imp_iff _ _).mp (ih hMF)
    rw [LModel.valid_imp_iff_satisfies]; exact fun s hs t hq => h1 (hs t hq)
  | er hc _ ih =>
    intro M hMF; have h1 := ih hMF
    rcases M with ⟨F', V, hV⟩; cases hMF
    rw [LModel.valid_imp_iff_satisfies]; intro s hs
    simp only [Model.satisfies_imp, LModel.toModel_frame] at hs
    obtain ⟨x, hxL, hrxs⟩ := hFC .condER hc s
    exact hs x s hrxs (h1 hxL)
  | nec hc _ ih =>
    intro M hMF; have h1 := ih hMF
    rcases M with ⟨F', V, hV⟩; cases hMF
    rw [LModel.valid_iff]; exact fun x hxL s hqx => h1 (hFC .condNec hc hxL hqx)

/-- Soundness of `HilbertL`: every formula derivable in `HilbertL C` is valid in every
`L`-model whose underlying `L`-frame satisfies all conditions in `C`. -/
theorem hilbertL_sound {C : Set Condition} {φ : Formula Pr} (h : HilbertL C φ) :
    ∀ {S : Type*} [PartialOrder S] (F : LFrame S),
      F.SatisfiesConds C → ∀ (M : LModel S Pr), M.frame = F → M.Valid φ :=
  fun F hFC M hMF => hilbertL_sound_aux (F := F) (M := M) hFC h hMF

/-- Semantic validity `φ ∈ L` of a formula across all `L`-models over `Type u` whose underlying
`L`-frame satisfies all conditions in `C`. -/
def ValidL {Pr : Type u} (C : Set Condition) (φ : Formula Pr) : Prop :=
  ∀ {S : Type u} [PartialOrder S] (F : LFrame S),
    F.SatisfiesConds C → ∀ (M : LModel S Pr), M.frame = F → M.Valid φ

omit [Infinite Pr] in
/-- Definitional unfolding of `ValidL`. -/
lemma validL_def (C : Set Condition) (φ : Formula Pr) :
    ValidL C φ =
      (∀ {S : Type u} [PartialOrder S] (F : LFrame S),
        F.SatisfiesConds C → ∀ (M : LModel S Pr), M.frame = F → M.Valid φ) := by rfl

omit [Infinite Pr] in
/-- Characterization of `ValidL`. -/
@[simp, grind =] lemma validL_iff (C : Set Condition) (φ : Formula Pr) :
    ValidL C φ ↔
      ∀ {S : Type u} [PartialOrder S] (F : LFrame S),
        F.SatisfiesConds C → ∀ (M : LModel S Pr), M.frame = F → M.Valid φ := by rfl

/-- Soundness of `HilbertL` stated in terms of `ValidL`: `Th(L) ⊆ L`. -/
theorem validL_of_hilbertL {C : Set Condition} {φ : Formula Pr} (h : HilbertL C φ) :
    ValidL C φ :=
  fun F hFC M hMF => hilbertL_sound h F hFC M hMF

/-- Under double negation `Condition.condDN` and `Condition.condBoxD`, `boxDPaperAxiom`
(`□¬p → ¬□p`) is derivable in `HilbertL C`. -/
theorem hilbertL_boxDPaperAxiom_of_condDN {C : Set Condition}
    (hDN : .condDN ∈ C) (hD : .condBoxD ∈ C) :
    HilbertL C (boxDPaperAxiom (Pr := Pr)) := by
  let p : Formula Pr := .var pVar0
  have hdn_inst : HilbertL C (p.iff (.neg (.neg p))) :=
    HilbertL.cond hDN condAxiom_condDN
  have hdni : HilbertL C (.imp p (.neg (.neg p))) :=
    HilbertL.mp (hilbertL_and_left C _ _) hdn_inst
  have hd_sub : HilbertL C (.imp (.box (.neg p)) (.neg (.box (.neg (.neg p))))) := by
    simpa [p, subst3_pVar0] using
      HilbertL.us (subst3 (.neg p) p p) (HilbertL.cond hD condAxiom_condBoxD)
  have hbox_dni : HilbertL C (.imp (.box p) (.box (.neg (.neg p)))) :=
    HilbertL.boxMon hdni
  exact hilbertL_imp_trans hd_sub (HilbertL.con hbox_dni)

/-- Soundness of `□¬p → ¬□p` (`boxDPaperAxiom`) when `.condBoxD ∈ C` and either `.condDN ∈ C` or
`∀ s, s ≤ F.star (F.star s)`. -/
theorem hilbertL_sound_boxDPaper {C : Set Condition} {S : Type*} [PartialOrder S]
    (F : LFrame S) (hFC : F.SatisfiesConds C) (hD : .condBoxD ∈ C)
    (hDN : .condDN ∈ C ∨ ∀ s, s ≤ F.star (F.star s))
    (M : LModel S Pr) (hMF : M.frame = F) :
    M.Valid (boxDPaperAxiom (Pr := Pr)) := by
  rcases M with ⟨F', V, hV⟩; cases hMF
  have hstar : ∀ s, s ≤ F'.star (F'.star s) :=
    hDN.elim (fun hdn s => le_of_eq (hFC .condDN hdn s).symm) id
  rw [boxDPaperAxiom_def, LModel.valid_imp_iff_satisfies]; intro s hs hbox
  simp only [Model.satisfies_box, Model.satisfies_neg, Model.satisfies_var,
    LModel.toModel_frame, LModel.toModel_val] at hs hbox
  obtain ⟨x, hqsx, hqssx⟩ := hFC .condBoxD hD s
  exact hs (F'.star x) hqsx (hV pVar0 (hstar x) (hbox x hqssx))

private inductive BoxDState : Type
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq

private instance : PartialOrder BoxDState where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private def boxDStar : BoxDState → BoxDState
  | .s0 => .s1
  | .s1 => .s3
  | .s2 => .s2
  | .s3 => .s2

private def boxDQ : BoxDState → BoxDState → Prop
  | .s0, v => v = .s3
  | .s1, v => v = .s1 ∨ v = .s3
  | .s2, v => v = .s2
  | .s3, v => v = .s1 ∨ v = .s2

private def boxDLFrame : LFrame BoxDState where
  RSet := { p | p.2.1 = p.2.2 }
  star := boxDStar
  QSet := { p | boxDQ p.1 p.2 }
  QLSet := { p | boxDQ p.1 p.2 }
  R_anti_left _ h := h
  R_anti_mid ht h := ht.trans h
  R_mono_right hu h := h.trans hu
  star_anti _ _ h := h ▸ rfl
  Q_anti_left h hq := h ▸ hq
  Q_mono_right h hq := h ▸ hq
  QL_anti_left h hq := h ▸ hq
  QL_mono_right h hq := h ▸ hq
  L := Set.univ
  L_upper _ _ _ h := h
  L_refl_witness _ := ⟨.s0, trivial, rfl⟩
  L_order _ h := h

/-- Counterexample showing that `boxDPaperAxiom` (`□¬p → ¬□p`) is not valid across all `L`-models
satisfying `Condition.condBoxD` alone when `s ≤ s**` is not assumed. -/
theorem not_valid_boxDPaperAxiom :
    ∃ (S : Type) (_ : PartialOrder S) (F : LFrame S) (M : LModel S Pr),
      F.SatisfiesConds {.condBoxD} ∧ M.frame = F ∧ ¬ M.Valid (boxDPaperAxiom (Pr := Pr)) := by
  let M : LModel BoxDState Pr :=
    { frame := boxDLFrame
      val := fun _ => { u | u = .s1 ∨ u = .s3 }
      val_upper := fun _ _ _ h hu => h ▸ hu }
  refine ⟨BoxDState, inferInstance, boxDLFrame, M, ?_, rfl, ?_⟩
  · intro c hc
    obtain rfl : c = .condBoxD := hc
    intro u
    cases u
    · exact ⟨.s1, rfl, Or.inl rfl⟩
    · exact ⟨.s1, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨.s2, rfl, rfl⟩
    · exact ⟨.s2, Or.inr rfl, rfl⟩
  · intro hval
    have h0 := (LModel.valid_imp_iff_satisfies M _ _).mp hval .s0
    have hboxneg : M.toModel.Satisfies .s0 (.box (.neg (.var pVar0))) := by
      intro v hv
      obtain rfl : v = .s3 := hv
      rintro (h | h) <;> cases h
    have hnbox : M.toModel.Satisfies .s0 (.neg (.box (.var pVar0))) := h0 hboxneg
    exact hnbox fun v hv => hv

/-! ### Non-Omniscience Witnesses in Relevant Modal Models -/

private def sugFusion (a b : Fin 4) : Fin 4 :=
  ⟨if a.1 + b.1 ≤ 3 then min a.1 b.1 else max a.1 b.1, by split_ifs <;> omega⟩

private def sugStar (a : Fin 4) : Fin 4 :=
  ⟨3 - a.1, by omega⟩

private lemma sugFusion_comm : ∀ a b : Fin 4, sugFusion a b = sugFusion b a := by decide

private lemma sugFusion_idem : ∀ a : Fin 4, sugFusion a a = a := by decide

private lemma sugFusion_assoc :
    ∀ a b c : Fin 4, sugFusion (sugFusion a b) c = sugFusion a (sugFusion b c) := by decide

private lemma sugFusion_mono_left :
    ∀ {a a' : Fin 4}, a' ≤ a → ∀ b : Fin 4, sugFusion a' b ≤ sugFusion a b := by decide

private lemma sugFusion_cp :
    ∀ {s t u : Fin 4}, sugFusion s t ≤ u → sugFusion s (sugStar u) ≤ sugStar t := by decide

private lemma sugFusion_refl : ∀ s : Fin 4, sugFusion ⟨2, by decide⟩ s ≤ s := by decide

private lemma sugFusion_order :
    ∀ {s t u : Fin 4}, 2 ≤ s.1 → sugFusion s t ≤ u → t ≤ u := by decide

private lemma sugFusion_rd : ∀ s : Fin 4, sugFusion s (sugStar s) ≤ s := by decide

private lemma sugFusion_m : ∀ {s t u : Fin 4}, sugFusion s t ≤ u → s ≤ u ∨ t ≤ u := by decide

private def sugLFrame (qRel : Fin 4 → Fin 4 → Prop)
    (hqAnti : ∀ {s s' t}, s' ≤ s → qRel s t → qRel s' t)
    (hqMono : ∀ {s t t'}, t ≤ t' → qRel s t → qRel s t') : LFrame (Fin 4) where
  RSet := { p | sugFusion p.1 p.2.1 ≤ p.2.2 }
  star := sugStar
  QSet := { p | qRel p.1 p.2 }
  QLSet := { p | 2 ≤ p.2.1 }
  R_anti_left hs hr := le_trans (sugFusion_mono_left hs _) hr
  R_anti_mid {s t t' u} ht hr := by
    change sugFusion s t' ≤ u
    change sugFusion s t ≤ u at hr
    rw [sugFusion_comm s t']
    rw [sugFusion_comm s t] at hr
    exact le_trans (sugFusion_mono_left ht s) hr
  R_mono_right hu hr := le_trans hr hu
  star_anti a b hab := by
    have h : a.1 ≤ b.1 := hab
    change 3 - b.1 ≤ 3 - a.1
    omega
  Q_anti_left := hqAnti
  Q_mono_right := hqMono
  QL_anti_left _ h := h
  QL_mono_right {s t t'} ht h := show 2 ≤ t'.1 from le_trans h (ht : t.1 ≤ t'.1)
  L := { s | 2 ≤ s.1 }
  L_upper a b hst hs := by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    exact le_trans hs (hst : a.1 ≤ b.1)
  L_refl_witness s := ⟨⟨2, by decide⟩, by simp, sugFusion_refl s⟩
  L_order {s t u} hs hr := by
    simp only [Set.mem_ofPred_eq] at hs
    exact sugFusion_order hs hr

private lemma sugLFrame_satisfies_rmC (qRel : Fin 4 → Fin 4 → Prop)
    (hqAnti : ∀ {s s' t}, s' ≤ s → qRel s t → qRel s' t)
    (hqMono : ∀ {s t t'}, t ≤ t' → qRel s t → qRel s t') :
    (sugLFrame qRel hqAnti hqMono).SatisfiesConds Condition.rmC := by
  intro c hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def, sugLFrame, Frame.R_def,
      Set.mem_ofPred_eq]
  · exact (by decide : ∀ s : Fin 4, sugStar (sugStar s) = s)
  · exact fun hr => sugFusion_cp hr
  · intro s t u v x hr1 hr2
    refine ⟨sugFusion t u, ?_, le_rfl⟩
    rw [← sugFusion_assoc]
    exact le_trans (sugFusion_mono_left hr1 u) hr2
  · intro s t u v x hr1 hr2
    refine ⟨sugFusion s u, ?_, le_rfl⟩
    rw [← sugFusion_assoc, sugFusion_comm t s, sugFusion_assoc, ← sugFusion_assoc]
    exact le_trans (sugFusion_mono_left hr1 u) hr2
  · intro s t u hr
    refine ⟨sugFusion s t, ?_, le_rfl⟩
    rw [← sugFusion_assoc, sugFusion_idem]
    exact hr
  · intro s hs
    exact (by decide : ∀ {s : Fin 4}, 2 ≤ s.1 → sugStar s ≤ s) hs
  · exact sugFusion_rd
  · intro s t u hr
    refine ⟨sugFusion s t, le_rfl, ?_⟩
    rw [sugFusion_assoc, sugFusion_idem]
    exact hr
  · intro s t u v x hr1 hr2
    refine ⟨sugFusion s u, le_rfl, ?_⟩
    rw [sugFusion_assoc, sugFusion_comm u t, ← sugFusion_assoc]
    exact le_trans (sugFusion_mono_left hr1 u) hr2
  · exact fun hr => sugFusion_m hr

/-- An `L`-model satisfying all conditions of `RM.C` (`Condition.rmC`) in which
`□(p ∧ ¬p) → □q` is invalid (inconsistent beliefs do not explode). -/
theorem not_valid_contradiction_explosion :
    ∃ (S : Type) (_ : PartialOrder S) (F : LFrame S) (M : LModel S Pr),
      F.SatisfiesConds Condition.rmC ∧ M.frame = F ∧
        ¬ M.Valid (.imp (.box (.and (.var pVar0) (.neg (.var pVar0)))) (.box (.var pVar1))) := by
  classical
  let F := sugLFrame (fun _ t => 2 ≤ t.1) (fun _ h => h)
    (fun {s t t'} ht h => le_trans h (ht : t.1 ≤ t'.1))
  let M : LModel (Fin 4) Pr :=
    { frame := F
      val := fun v => if v = pVar0 then { s | 2 ≤ s.1 } else { s | 3 ≤ s.1 }
      val_upper := fun v a b hab ha => by
        by_cases hv : v = pVar0 <;> simp only [hv, ↓reduceIte, Set.mem_ofPred_eq] at ha ⊢ <;>
          exact le_trans ha (hab : a.1 ≤ b.1) }
  refine ⟨Fin 4, inferInstance, F, M, sugLFrame_satisfies_rmC _ _ _, rfl, ?_⟩
  intro hval
  have h2 := (LModel.valid_imp_iff_satisfies M _ _).mp hval ⟨2, by decide⟩
  have hbox : M.toModel.Satisfies ⟨2, by decide⟩
      (.box (.and (.var pVar0) (.neg (.var pVar0)))) := by
    rw [Model.satisfies_box]
    intro t ht
    simp only [LModel.toModel_frame, Frame.Q_def, M, F, sugLFrame, Set.mem_ofPred_eq] at ht
    rw [Model.satisfies_and, Model.satisfies_var, Model.satisfies_neg, Model.satisfies_var]
    simp only [LModel.toModel_val, LModel.toModel_frame, M, F, sugLFrame, ↓reduceIte,
      Set.mem_ofPred_eq]
    refine ⟨ht, ?_⟩
    simp only [sugStar]
    omega
  have hboxq := h2 hbox
  rw [Model.satisfies_box] at hboxq
  have hq : M.toModel.Satisfies ⟨2, by decide⟩ (.var pVar1) :=
    hboxq ⟨2, by decide⟩ (by simp [M, F, sugLFrame, Frame.Q_def])
  rw [Model.satisfies_var] at hq
  simp [M] at hq

/-- An `L`-model satisfying all conditions of `RM.C` in which `p → p` is valid while `□(p → p)`
is invalid, witnessing failure of the necessitation rule `(Nec)` whenever `(Nec)` is not assumed. -/
theorem not_valid_nec_bmC :
    ∃ (S : Type) (_ : PartialOrder S) (F : LFrame S) (M : LModel S Pr),
      F.SatisfiesConds Condition.rmC ∧ M.frame = F ∧
        M.Valid (.imp (.var pVar0) (.var pVar0)) ∧
        ¬ M.Valid (.box (.imp (.var pVar0) (.var pVar0))) := by
  let F := sugLFrame (fun _ _ => True) (fun _ h => h) (fun _ h => h)
  let M : LModel (Fin 4) Pr :=
    { frame := F
      val := fun _ => { s | 3 ≤ s.1 }
      val_upper := fun _ a b hab ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact le_trans ha (hab : a.1 ≤ b.1) }
  refine ⟨Fin 4, inferInstance, F, M, sugLFrame_satisfies_rmC _ _ _, rfl,
    hilbertL_sound (hilbertL_imp_refl Condition.rmC _) F (sugLFrame_satisfies_rmC _ _ _) M rfl, ?_⟩
  intro hval
  rw [LModel.valid_iff] at hval
  have h2 : M.toModel.Satisfies ⟨2, by decide⟩ (.box (.imp (.var pVar0) (.var pVar0))) :=
    hval ⟨2, by decide⟩ (by simp [M, F, sugLFrame])
  rw [Model.satisfies_box] at h2
  have h0 : M.toModel.Satisfies ⟨0, by decide⟩ (.imp (.var pVar0) (.var pVar0)) :=
    h2 ⟨0, by decide⟩ (by simp [M, F, sugLFrame, Frame.Q_def])
  rw [Model.satisfies_imp] at h0
  have hfalse : M.toModel.Satisfies ⟨0, by decide⟩ (.var pVar0) :=
    h0 ⟨3, by decide⟩ ⟨0, by decide⟩
      (by simp only [LModel.toModel_frame, Frame.R_def, M, F, sugLFrame, Set.mem_ofPred_eq]; decide)
      (by simp [Model.satisfies_var, M])
  rw [Model.satisfies_var] at hfalse
  simp [M] at hfalse

/-- An `L`-model satisfying all modular frame conditions other than `Condition.condNec` in which
`p → p` is valid while `□(p → p)` is invalid, witnessing failure of `(Nec)` whenever `.condNec`
is omitted. -/
theorem not_valid_nec_all :
    ∃ (S : Type) (_ : PartialOrder S) (F : LFrame S) (M : LModel S Pr),
      F.SatisfiesConds { c | c ≠ .condNec } ∧ M.frame = F ∧
        M.Valid (.imp (.var pVar0) (.var pVar0)) ∧
        ¬ M.Valid (.box (.imp (.var pVar0) (.var pVar0))) := by
  let F := sugLFrame (fun _ _ => True) (fun _ h => h) (fun _ h => h)
  let M : LModel (Fin 4) Pr :=
    { frame := F
      val := fun _ => { s | 3 ≤ s.1 }
      val_upper := fun _ a b hab ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact le_trans ha (hab : a.1 ≤ b.1) }
  have hrm : F.SatisfiesConds Condition.rmC := sugLFrame_satisfies_rmC _ _ _
  have hcond : F.SatisfiesConds { c | c ≠ .condNec } := by
    intro c hnec
    cases c with
    | condDN => exact hrm .condDN Condition.condDN_mem_rmC
    | condCp => exact hrm .condCp Condition.condCp_mem_rmC
    | condWB => exact hrm .condWB Condition.condWB_mem_rmC
    | condX => exact hrm .condX Condition.condX_mem_rmC
    | condRd => exact hrm .condRd Condition.condRd_mem_rmC
    | condB => exact hrm .condB Condition.condB_mem_rmC
    | condCB => exact hrm .condCB Condition.condCB_mem_rmC
    | condW => exact hrm .condW Condition.condW_mem_rmC
    | condC => exact hrm .condC Condition.condC_mem_rmC
    | condM => exact hrm .condM Condition.condM_mem_rmC
    | condER => exact F.satisfiesCond_condER_of_condC (hrm .condC Condition.condC_mem_rmC)
    | condNec => exact (hnec rfl).elim
    | condBoxK =>
      intro s t u x hr hq
      exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, trivial, trivial,
        (by decide : ∀ u : Fin 4, sugFusion ⟨0, by decide⟩ ⟨0, by decide⟩ ≤ u) u⟩
    | condBoxT =>
      intro s
      trivial
    | condBoxD =>
      intro s
      exact ⟨0, trivial, trivial⟩
    | condBox4 =>
      intro s t u h1 h2
      trivial
    | condBox5 =>
      intro s t u h1 h2
      trivial
  refine ⟨Fin 4, inferInstance, F, M, hcond, rfl,
    hilbertL_sound (hilbertL_imp_refl Condition.rmC _) F hrm M rfl, ?_⟩
  intro hval
  rw [LModel.valid_iff] at hval
  have h2 : M.toModel.Satisfies ⟨2, by decide⟩ (.box (.imp (.var pVar0) (.var pVar0))) :=
    hval ⟨2, by decide⟩ (by simp [M, F, sugLFrame])
  rw [Model.satisfies_box] at h2
  have h0 : M.toModel.Satisfies ⟨0, by decide⟩ (.imp (.var pVar0) (.var pVar0)) :=
    h2 ⟨0, by decide⟩ (by simp [M, F, sugLFrame, Frame.Q_def])
  rw [Model.satisfies_imp] at h0
  have hfalse : M.toModel.Satisfies ⟨0, by decide⟩ (.var pVar0) :=
    h0 ⟨3, by decide⟩ ⟨0, by decide⟩
      (by simp only [LModel.toModel_frame, Frame.R_def, M, F, sugLFrame, Set.mem_ofPred_eq]; decide)
      (by simp [Model.satisfies_var, M])
  rw [Model.satisfies_var] at hfalse
  simp [M] at hfalse

/-- For every modular condition set `C : Set Condition` not containing `Condition.condNec`,
`□(p → p)` is not derivable in `HilbertL C`. -/
theorem not_hilbertL_nec {C : Set Condition} (hNec : .condNec ∉ C) :
    ¬ HilbertL C (.box (.imp (.var (pVar0 : Pr)) (.var pVar0))) := by
  intro hprov
  obtain ⟨S, _, F, M, hC, rfl, _, hnot⟩ := not_valid_nec_all (Pr := Pr)
  exact hnot (hilbertL_sound hprov M.frame (fun c hc => hC c fun h => hNec (h ▸ hc)) M rfl)

/-- An `L`-model satisfying all conditions of `RM.C` (`Condition.rmC`) in which the positive
paradox `p → (q → p)` is invalid, hence `⊬_{RM.C} p → (q → p)`. -/
theorem not_hilbertL_imp_weakening_rmC :
    ¬ HilbertL Condition.rmC
        (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) := by
  classical
  intro hprov
  let F := sugLFrame (fun _ _ => True) (fun _ h => h) (fun _ h => h)
  let M : LModel (Fin 4) Pr :=
    { frame := F
      val := fun v => if v = pVar0 then { s | 2 ≤ s.1 } else { s | 1 ≤ s.1 }
      val_upper := fun v a b hab ha => by
        by_cases hv : v = pVar0 <;> simp only [hv, ↓reduceIte, Set.mem_ofPred_eq] at ha ⊢ <;>
          exact le_trans ha (hab : a.1 ≤ b.1) }
  have hval := hilbertL_sound hprov F (sugLFrame_satisfies_rmC _ _ _) M rfl
  have h2 := (LModel.valid_imp_iff_satisfies M _ _).mp hval ⟨2, by decide⟩
  have hp2 : M.toModel.Satisfies ⟨2, by decide⟩ (.var pVar0) := by
    simp [Model.satisfies_var, M]
  have hqp := h2 hp2
  rw [Model.satisfies_imp] at hqp
  have hp1 : M.toModel.Satisfies ⟨1, by decide⟩ (.var pVar0) :=
    hqp ⟨1, by decide⟩ ⟨1, by decide⟩
      (by simp only [LModel.toModel_frame, Frame.R_def, M, F, sugLFrame, Set.mem_ofPred_eq]; decide)
      (by simp [Model.satisfies_var, M])
  rw [Model.satisfies_var] at hp1
  simp [M] at hp1

private lemma sugLFrame_le_satisfies_univ :
    (sugLFrame (fun s t => s ≤ t) (fun hs h => le_trans hs h)
      (fun ht h => le_trans h ht)).SatisfiesConds Set.univ := by
  let F := sugLFrame (fun s t => s ≤ t) (fun hs h => le_trans hs h)
    (fun ht h => le_trans h ht)
  have hrm : F.SatisfiesConds Condition.rmC := sugLFrame_satisfies_rmC _ _ _
  intro c _
  cases c with
  | condDN => exact hrm .condDN Condition.condDN_mem_rmC
  | condCp => exact hrm .condCp Condition.condCp_mem_rmC
  | condWB => exact hrm .condWB Condition.condWB_mem_rmC
  | condX => exact hrm .condX Condition.condX_mem_rmC
  | condRd => exact hrm .condRd Condition.condRd_mem_rmC
  | condB => exact hrm .condB Condition.condB_mem_rmC
  | condCB => exact hrm .condCB Condition.condCB_mem_rmC
  | condW => exact hrm .condW Condition.condW_mem_rmC
  | condC => exact hrm .condC Condition.condC_mem_rmC
  | condM => exact hrm .condM Condition.condM_mem_rmC
  | condER => exact F.satisfiesCond_condER_of_condC (hrm .condC Condition.condC_mem_rmC)
  | condNec =>
    intro x s hx hq
    change x ≤ s at hq
    exact F.L_upper hq hx
  | condBoxK =>
    intro s t u x hr hq
    change sugFusion s t ≤ x at hr
    change x ≤ u at hq
    exact ⟨t, s, (le_rfl : t ≤ t), (le_rfl : s ≤ s),
      show sugFusion s t ≤ u from le_trans hr hq⟩
  | condBoxT =>
    intro s
    change s ≤ s
    exact le_rfl
  | condBoxD =>
    intro s
    refine ⟨sugStar s, ?_, ?_⟩
    · change s ≤ sugStar (sugStar s)
      have hdn : sugStar (sugStar s) = s :=
        (by decide : ∀ s : Fin 4, sugStar (sugStar s) = s) s
      exact le_of_eq hdn.symm
    · change sugStar s ≤ sugStar s
      exact le_rfl
  | condBox4 =>
    intro s t u h1 h2
    change s ≤ t at h1
    change t ≤ u at h2
    change s ≤ u
    exact le_trans h1 h2
  | condBox5 =>
    intro s t u h1 h2
    change F.star s ≤ u at h1
    change s ≤ t at h2
    change F.star t ≤ u
    exact le_trans (F.star_anti h2) h1

/-- An `L`-model satisfying all seventeen modular frame conditions (`Set.univ`) simultaneously in
which `□(p ∧ ¬p) → □q` is invalid (inconsistent beliefs do not explode in any logic `L` of
Section 2, including all modal extensions `.R`, `.K`, `.T`, `.D`, `.4`, `.5`). -/
theorem not_valid_contradiction_explosion_all :
    ∃ (S : Type) (_ : PartialOrder S) (F : LFrame S) (M : LModel S Pr),
      F.SatisfiesConds Set.univ ∧ M.frame = F ∧
        ¬ M.Valid (.imp (.box (.and (.var pVar0) (.neg (.var pVar0)))) (.box (.var pVar1))) := by
  classical
  let F := sugLFrame (fun s t => s ≤ t) (fun hs h => le_trans hs h)
    (fun ht h => le_trans h ht)
  let M : LModel (Fin 4) Pr :=
    { frame := F
      val := fun v => if v = pVar0 then { s | 2 ≤ s.1 } else { s | 3 ≤ s.1 }
      val_upper := fun v a b hab ha => by
        by_cases hv : v = pVar0 <;> simp only [hv, ↓reduceIte, Set.mem_ofPred_eq] at ha ⊢ <;>
          exact le_trans ha (hab : a.1 ≤ b.1) }
  refine ⟨Fin 4, inferInstance, F, M, sugLFrame_le_satisfies_univ, rfl, ?_⟩
  intro hval
  have h2 := (LModel.valid_imp_iff_satisfies M _ _).mp hval ⟨2, by decide⟩
  have hbox : M.toModel.Satisfies ⟨2, by decide⟩
      (.box (.and (.var pVar0) (.neg (.var pVar0)))) := by
    rw [Model.satisfies_box]
    intro t ht
    have ht2 : 2 ≤ t.1 := (ht : ⟨2, by decide⟩ ≤ t)
    rw [Model.satisfies_and, Model.satisfies_var, Model.satisfies_neg, Model.satisfies_var]
    simp only [LModel.toModel_val, LModel.toModel_frame, M, F, sugLFrame, ↓reduceIte,
      Set.mem_ofPred_eq]
    refine ⟨ht2, ?_⟩
    simp only [sugStar]
    omega
  have hboxq := h2 hbox
  rw [Model.satisfies_box] at hboxq
  have hq : M.toModel.Satisfies ⟨2, by decide⟩ (.var pVar1) :=
    hboxq ⟨2, by decide⟩ (by simp [M, F, sugLFrame, Frame.Q_def])
  rw [Model.satisfies_var] at hq
  simp [M] at hq

/-- For every modular condition set `C : Set Condition`, `□(p ∧ ¬p) → □q` is not derivable in
`HilbertL C`. -/
theorem not_hilbertL_contradiction_explosion (C : Set Condition) :
    ¬ HilbertL C
        (.imp (.box (.and (.var (pVar0 : Pr)) (.neg (.var pVar0)))) (.box (.var pVar1))) := by
  intro hprov
  obtain ⟨S, _, F, M, hU, rfl, hnot⟩ := not_valid_contradiction_explosion_all (Pr := Pr)
  exact hnot (hilbertL_sound hprov M.frame (fun c _ => hU c trivial) M rfl)

/-- For every modular condition set `C : Set Condition`, positive weakening `p → (q → p)` is not
derivable in `HilbertL C`. -/
theorem not_hilbertL_imp_weakening (C : Set Condition) :
    ¬ HilbertL C
        (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) := by
  classical
  intro hprov
  let F := sugLFrame (fun s t => s ≤ t) (fun hs h => le_trans hs h)
    (fun ht h => le_trans h ht)
  let M : LModel (Fin 4) Pr :=
    { frame := F
      val := fun v => if v = pVar0 then { s | 2 ≤ s.1 } else { s | 1 ≤ s.1 }
      val_upper := fun v a b hab ha => by
        by_cases hv : v = pVar0 <;> simp only [hv, ↓reduceIte, Set.mem_ofPred_eq] at ha ⊢ <;>
          exact le_trans ha (hab : a.1 ≤ b.1) }
  have hval := hilbertL_sound hprov F (fun c _ => sugLFrame_le_satisfies_univ c trivial) M rfl
  have h2 := (LModel.valid_imp_iff_satisfies M _ _).mp hval ⟨2, by decide⟩
  have hp2 : M.toModel.Satisfies ⟨2, by decide⟩ (.var pVar0) := by
    simp [Model.satisfies_var, M]
  have hqp := h2 hp2
  rw [Model.satisfies_imp] at hqp
  have hp1 : M.toModel.Satisfies ⟨1, by decide⟩ (.var pVar0) :=
    hqp ⟨1, by decide⟩ ⟨1, by decide⟩
      (by simp only [LModel.toModel_frame, Frame.R_def, M, F, sugLFrame, Set.mem_ofPred_eq]; decide)
      (by simp [Model.satisfies_var, M])
  rw [Model.satisfies_var] at hp1
  simp [M] at hp1

private inductive IrState : Type
  | l
  | a
  | b
  deriving DecidableEq

private instance : PartialOrder IrState where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private def irStar : IrState → IrState
  | .l => .l
  | .a => .b
  | .b => .a

/-- An `L`-model satisfying `TW.C` (`Condition.twC`, which includes contraposition `(Cp)`) in
which `□(p → q) → (□¬q → □¬p)` is invalid, witnessing failure of implicational regularity `(IR)`. -/
theorem not_valid_ir_cp :
    ∃ (S : Type) (_ : PartialOrder S) (F : LFrame S) (M : LModel S Pr),
      F.SatisfiesConds Condition.twC ∧ M.frame = F ∧
        ¬ M.Valid (.imp (.box (.imp (.var pVar0) (.var pVar1)))
            (.imp (.box (.neg (.var pVar1))) (.box (.neg (.var pVar0))))) := by
  classical
  let F : LFrame IrState :=
    { RSet := { p | p.1 = .l ∧ p.2.1 = p.2.2 }
      star := irStar
      QSet := { p | p.1 = .l ∧ p.2 = .a }
      QLSet := { p | p.1 = p.2 }
      R_anti_left := fun h1 h2 => h1 ▸ h2
      R_anti_mid := fun h1 h2 => ⟨h2.1, h1.trans h2.2⟩
      R_mono_right := fun h1 h2 => ⟨h2.1, h2.2.trans h1⟩
      star_anti := fun _ _ h => h ▸ rfl
      Q_anti_left := fun h1 h2 => h1 ▸ h2
      Q_mono_right := fun h1 h2 => h1 ▸ h2
      QL_anti_left := fun h1 h2 => h1.trans h2
      QL_mono_right := fun h1 h2 => h2.trans h1
      L := {.l}
      L_upper := fun _ _ h1 h2 => h1 ▸ h2
      L_refl_witness := fun _ => ⟨.l, rfl, rfl, rfl⟩
      L_order := fun _ h => h.2 }
  let M : LModel IrState Pr :=
    { frame := F
      val := fun v => if v = pVar0 then {.b} else ∅
      val_upper := fun _ _ _ h1 h2 => h1 ▸ h2 }
  refine ⟨IrState, inferInstance, F, M, ?_, rfl, ?_⟩
  · intro c hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def, F, Frame.R_def,
        Set.mem_ofPred_eq]
    · rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro _ _ u _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨u, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro _ _ u _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨u, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro hval
    have hl := (LModel.valid_imp_iff_satisfies M _ _).mp hval .l
    have hboximp : M.toModel.Satisfies .l (.box (.imp (.var pVar0) (.var pVar1))) := by
      rw [Model.satisfies_box]
      rintro _ ⟨_, rfl⟩
      rw [Model.satisfies_imp]
      rintro t u ⟨h, _⟩
      cases h
    have hboxnq : M.toModel.Satisfies .l (.box (.neg (.var pVar1))) := by
      rw [Model.satisfies_box]
      rintro _ ⟨_, rfl⟩
      rw [Model.satisfies_neg, Model.satisfies_var]
      simp [M, F, irStar]
    have himp2 := hl hboximp
    rw [Model.satisfies_imp] at himp2
    have hboxnp := himp2 .l .l ⟨rfl, rfl⟩ hboxnq
    rw [Model.satisfies_box] at hboxnp
    have hanp : M.toModel.Satisfies .a (.neg (.var pVar0)) := hboxnp .a ⟨rfl, rfl⟩
    rw [Model.satisfies_neg, Model.satisfies_var] at hanp
    exact hanp (by simp [M, F, irStar])

end Soundness

end Papers.arxiv_2206_03109
