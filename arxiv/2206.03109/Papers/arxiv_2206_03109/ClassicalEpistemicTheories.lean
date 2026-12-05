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

public import Papers.arxiv_2206_03109.RelevantTheories
public import Papers.arxiv_2206_03109.ClassicalEpistemicHilbert
import Mathlib.Order.Zorn

/-!
# Unconditional `□_L` Exactness, `CL`-Theories, and the Classical Prime Extension Lemma

Exactness of the `□_L`-embedding `⊢_L φ ↔ ⊢_CL □_L φ` for all modular condition sets `C`,
unboxing `⊢_CL □_L φ → ⊢_CL φ` in `(Nec)`-free extensions, theory notions for `CL`
(`CL`-theories, prime `CL`-theories, maximal `CL`-consistent theories), inclusion of prime
`CL`-theories in prime `L`-theories, `CL`-independence, and the classical prime extension
(Lindenbaum) lemma.

## Main declarations

- `Papers.«arxiv-2206.03109».hilbertL_of_hilbertCL_boxL`,
  `Papers.«arxiv-2206.03109».hilbertL_iff_hilbertCL_boxL`: unconditional exactness of `□_L`
  between `HilbertL C` and `HilbertCL C`.
- `Papers.«arxiv-2206.03109».hilbertCL_of_hilbertCL_boxL_no_nec`,
  `Papers.«arxiv-2206.03109».hilbertCL_imp_weakening_and_not_boxL_rmC`,
  `Papers.«arxiv-2206.03109».hilbertCL_imp_weakening_and_not_boxL`: unboxing of `□_L`
  without `(Nec)` and failure of its converse across all modular condition sets.
- `Papers.«arxiv-2206.03109».theoremsCL`, `Papers.«arxiv-2206.03109».IsTheoryCL`,
  `Papers.«arxiv-2206.03109».IsPrimeTheoryCL`, `Papers.«arxiv-2206.03109».IsMaxConsistentCL`:
  theorem sets and `CL`-theory classes.
- `Papers.«arxiv-2206.03109».IsTheoryCL.isTheoryL`,
  `Papers.«arxiv-2206.03109».IsPrimeTheoryCL.isPrimeTheoryL`: every (prime) `CL`-theory is a
  (prime) `L`-theory.
- `Papers.«arxiv-2206.03109».IndependentCL`,
  `Papers.«arxiv-2206.03109».independentCL_iff_finset`: `CL`-independence of formula-set pairs
  and its finite-subset characterization.
- `Papers.«arxiv-2206.03109».extension_CL`,
  `Papers.«arxiv-2206.03109».extension_CL_inter_eq_empty`: classical prime extension theorem.
- `Papers.«arxiv-2206.03109».theoremsCL_subset_of_nonempty_isTheoryCL`,
  `Papers.«arxiv-2206.03109».neg_not_mem_iff_mem_of_primeTheoryCL`,
  `Papers.«arxiv-2206.03109».isPrimeTheoryCL_iff_isMaxConsistentCL`: theorem inclusion, negation
  completeness, and equivalence between non-empty proper prime `CL`-theories and maximal
  `CL`-consistent theories.

## Source correspondence

Corresponds to Section 5 (`\label{sec: axiomatisation}`) of `arXiv:2206.03109v1`:
- Lemma 5.3 (`\label{lem:L-CL}`, `main.tex:423–430`): `hilbertL_of_hilbertCL_boxL`,
  `hilbertL_iff_hilbertCL_boxL`.
- Proposition 5.4(2) & non-converse (`main.tex:438`, `445`):
  `hilbertCL_of_hilbertCL_boxL_no_nec`, `hilbertCL_imp_weakening_and_not_boxL_rmC`.
- `CL`-theories & `CL`-independence (`main.tex:458–460`): `theoremsCL`, `IsTheoryCL`,
  `IsPrimeTheoryCL`, `IndependentCL`, `independentCL_iff_finset`.
- Lemma 5.6(2) (`\label{lem:extension}`, `main.tex:466–473`): `extension_CL`,
  `extension_CL_inter_eq_empty`.
- Maximal `CL`-consistency & theorem inclusion (`main.tex:475`): `IsMaxConsistentCL`,
  `theoremsCL_subset_of_nonempty_isTheoryCL`, `neg_not_mem_iff_mem_of_primeTheoryCL`,
  `isPrimeTheoryCL_iff_isMaxConsistentCL`.
- Well-definedness remark (`main.tex:491`): `IsTheoryCL.isTheoryL`,
  `IsPrimeTheoryCL.isPrimeTheoryL`.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### Unconditional Exactness of `□_L` Between `HilbertL` and `HilbertCL` -/

section PlusWorldHelpers

private lemma plusWModel_valid_iff_world {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (ψ : Formula Pr) :
    (plusWModel M).Valid ψ ↔ (plusWModel M).toModel.Satisfies .world ψ := by
  rw [WModel.valid_iff, plusWModel_frame, plusWFrame_W]
  simp

private lemma plusWModel_world_neg_iff {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (φ : Formula Pr) :
    (plusWModel M).toModel.Satisfies .world (.neg φ) ↔
      ¬ (plusWModel M).toModel.Satisfies .world φ := by
  have hw : (.world : PlusState S) ∈ (plusWModel M).frame.W := by
    rw [plusWModel_frame, plusWFrame_W]; exact Set.mem_singleton _
  exact (plusWModel M).satisfies_world_neg_iff hw φ

private lemma plusWModel_world_imp_iff {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (φ ψ : Formula Pr) :
    (plusWModel M).toModel.Satisfies .world (.imp φ ψ) ↔
      ((plusWModel M).toModel.Satisfies .world φ →
        (plusWModel M).toModel.Satisfies .world ψ) := by
  have hw : (.world : PlusState S) ∈ (plusWModel M).frame.W := by
    rw [plusWModel_frame, plusWFrame_W]; exact Set.mem_singleton _
  rw [(plusWModel M).satisfies_world_imp_iff hw, imp_iff_not_or]

private lemma plusWModel_satisfies_one {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (α : Formula Pr) :
    (plusWModel M).toModel.Satisfies .one α := by
  have htop := boundedModel_satisfies_top (plusWModel M).toBoundedModel α
  rwa [WModel.toBoundedModel_toModel, PlusState.top_eq_one] at htop

private lemma plusWModel_world_satisfies_box_iff {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (α : Formula Pr) :
    (plusWModel M).toModel.Satisfies .world (.box α) ↔
      (plusWModel M).toModel.Satisfies .world α := by
  rw [Model.satisfies_box]
  constructor
  · intro h
    apply h .world
    rw [WModel.toModel_frame, plusWModel_frame, plusWFrame_Q]
    exact PlusState.plusQ_world M.frame.toFrame
  · intro hw t hq
    rw [WModel.toModel_frame, plusWModel_frame, plusWFrame_Q] at hq
    rcases PlusState.world_plusQ_cases hq with rfl | rfl
    · exact hw
    · exact plusWModel_satisfies_one M α

private def noBoxL {Pr : Type*} : Formula Pr → Bool
  | .var _ => true
  | .and φ ψ | .or φ ψ | .imp φ ψ => noBoxL φ && noBoxL ψ
  | .neg φ | .box φ => noBoxL φ
  | .boxL _ => false

private def evalWorldB {Pr : Type*} (v : Pr → Bool) : Formula Pr → Bool
  | .var p => v p
  | .and φ ψ => evalWorldB v φ && evalWorldB v ψ
  | .or φ ψ => evalWorldB v φ || evalWorldB v ψ
  | .imp φ ψ => (!evalWorldB v φ) || evalWorldB v ψ
  | .neg φ => !evalWorldB v φ
  | .box φ => evalWorldB v φ
  | .boxL _ => false

private lemma plusWModel_world_subst_iff_evalWorldB {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (σ : Pr → Formula Pr) {φ : Formula Pr} (hnb : noBoxL φ = true) :
    (plusWModel M).toModel.Satisfies .world (φ.subst σ) ↔
      evalWorldB (fun p =>
        @decide ((plusWModel M).toModel.Satisfies .world (σ p))
          (Classical.propDecidable _)) φ = true := by
  classical
  induction φ with
  | var p => simp [evalWorldB]
  | and α β ihα ihβ =>
    simp only [noBoxL, Bool.and_eq_true] at hnb
    rw [Formula.subst_and, Model.satisfies_and, ihα hnb.1, ihβ hnb.2]
    simp [evalWorldB]
  | or α β ihα ihβ =>
    simp only [noBoxL, Bool.and_eq_true] at hnb
    rw [Formula.subst_or, Model.satisfies_or, ihα hnb.1, ihβ hnb.2]
    simp [evalWorldB]
  | imp α β ihα ihβ =>
    simp only [noBoxL, Bool.and_eq_true] at hnb
    rw [Formula.subst_imp, plusWModel_world_imp_iff, ihα hnb.1, ihβ hnb.2]
    simp [evalWorldB, imp_iff_not_or]
  | neg α ihα =>
    rw [Formula.subst_neg, plusWModel_world_neg_iff, ihα hnb]
    simp [evalWorldB]
  | box α ihα =>
    rw [Formula.subst_box, plusWModel_world_satisfies_box_iff, ihα hnb]
    rfl
  | boxL _ => cases hnb

private lemma plusWModel_world_of_evalWorldB {S Pr : Type*} [PartialOrder S]
    (M : LModel S Pr) (σ : Pr → Formula Pr) {φ : Formula Pr} (hnb : noBoxL φ = true)
    (hev : ∀ v : Pr → Bool, evalWorldB v φ = true) :
    (plusWModel M).toModel.Satisfies .world (φ.subst σ) :=
  (plusWModel_world_subst_iff_evalWorldB M σ hnb).mpr (hev _)

end PlusWorldHelpers

section BoxLExactness

variable {Pr : Type u} [Infinite Pr]

private lemma canonicalPlus_valid_boxL_iff (C : Set Condition) (α : Formula Pr) :
    (plusWModel (canonicalLModel (Pr := Pr) C)).Valid (.boxL α) ↔
      (plusWModel (canonicalLModel (Pr := Pr) C)).toModel.Satisfies .world α ∧
        HilbertL C α := by
  let M₀ := canonicalLModel (Pr := Pr) C
  rw [wModel_valid_boxL_iff_toLModel_valid, LModel.valid_iff, hilbertL_iff_canonicalLModel_valid,
    LModel.valid_iff]
  simp only [WModel.toLModel_frame, WFrame.toLFrame_L, plusWModel_frame, WModel.toLModel_toModel]
  constructor
  · intro h
    refine ⟨h .world ((mem_plusWFrame_qlImage_iff M₀.frame .world).mpr trivial), fun s hsL => ?_⟩
    exact (plusWModel_satisfies_of_iff M₀ s α).mp
      (h (.of s) ((mem_plusWFrame_qlImage_iff M₀.frame (.of s)).mpr hsL))
  · rintro ⟨hw, hL⟩ a ha
    rw [mem_plusWFrame_qlImage_iff] at ha
    cases a with
    | of s => exact (plusWModel_satisfies_of_iff M₀ s α).mpr (hL s ha)
    | world => exact hw
    | zero => exact False.elim ha
    | one => exact plusWModel_satisfies_one M₀ α

private lemma canonicalPlus_world_boxL_iff (C : Set Condition) (α : Formula Pr) :
    (plusWModel (canonicalLModel (Pr := Pr) C)).toModel.Satisfies .world (.boxL α) ↔
      (plusWModel (canonicalLModel (Pr := Pr) C)).toModel.Satisfies .world α ∧
        HilbertL C α := by
  rw [← plusWModel_valid_iff_world, canonicalPlus_valid_boxL_iff]

private lemma canonicalPlus_world_of_hilbertL {C : Set Condition} {α : Formula Pr}
    (h : HilbertL C α) (σ : Pr → Formula Pr) :
    (plusWModel (canonicalLModel (Pr := Pr) C)).toModel.Satisfies .world (α.subst σ) := by
  let M₀ := canonicalLModel (Pr := Pr) C
  induction h generalizing σ with
  | base hax =>
    rw [isBaseAxiomL_iff] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
      simp only [Formula.subst_imp, Formula.subst_and, Formula.subst_boxL,
        plusWModel_world_imp_iff, Model.satisfies_and, canonicalPlus_world_boxL_iff]
      exact fun ⟨⟨hwp, hLp⟩, ⟨hwq, hLq⟩⟩ => ⟨⟨hwp, hwq⟩, HilbertL.adj hLp hLq⟩
    all_goals
      exact plusWModel_world_of_evalWorldB M₀ σ rfl fun v => by
        simp only [evalWorldB]
        cases v pVar0 <;> cases v pVar1 <;> cases v pVar2 <;> rfl
  | @cond c φ hc hax =>
    rw [condAxiom_def] at hax
    cases c with
    | condER | condNec => cases hax
    | _ =>
      injection hax with hφ; subst hφ
      exact plusWModel_world_of_evalWorldB M₀ σ rfl fun v => by
        simp only [Formula.iff_def, evalWorldB]
        cases v pVar0 <;> cases v pVar1 <;> cases v pVar2 <;> rfl
  | us τ _ ih =>
    rw [Formula.subst_subst]
    exact ih (fun p => (τ p).subst σ)
  | mp _ _ ih1 ih2 =>
    have h1 := ih1 σ
    rw [Formula.subst_imp, plusWModel_world_imp_iff] at h1
    exact h1 (ih2 σ)
  | adj _ _ ih1 ih2 =>
    rw [Formula.subst_and, Model.satisfies_and]
    exact ⟨ih1 σ, ih2 σ⟩
  | aff _ _ ih1 ih2 =>
    have h1 := ih1 σ; have h2 := ih2 σ
    simp only [Formula.subst_imp, plusWModel_world_imp_iff] at h1 h2 ⊢
    exact fun hpq hp' => h2 (hpq (h1 hp'))
  | con _ ih =>
    have h1 := ih σ
    simp only [Formula.subst_imp, Formula.subst_neg, plusWModel_world_imp_iff,
      plusWModel_world_neg_iff] at h1 ⊢
    exact fun hnq hp => hnq (h1 hp)
  | boxLMon h1 ih =>
    have hw := ih σ
    rw [Formula.subst_imp, plusWModel_world_imp_iff] at hw
    simp only [Formula.subst_imp, Formula.subst_boxL, plusWModel_world_imp_iff,
      canonicalPlus_world_boxL_iff]
    exact fun ⟨hwφ, hLφ⟩ => ⟨hw hwφ, HilbertL.mp (HilbertL.us σ h1) hLφ⟩
  | boxMon _ ih =>
    have hw := ih σ
    rw [Formula.subst_imp, plusWModel_world_imp_iff] at hw
    simp only [Formula.subst_imp, Formula.subst_box, plusWModel_world_imp_iff,
      plusWModel_world_satisfies_box_iff]
    exact hw
  | er _ _ ih =>
    simp only [Formula.subst_imp, plusWModel_world_imp_iff]
    exact fun hpq => hpq (ih σ)
  | nec _ _ ih =>
    rw [Formula.subst_box, plusWModel_world_satisfies_box_iff]
    exact ih σ

private lemma canonicalPlus_valid_boxL_of_hilbertL {C : Set Condition} {χ : Formula Pr}
    (hL : HilbertL C χ) :
    (plusWModel (canonicalLModel (Pr := Pr) C)).Valid (.boxL χ) := by
  rw [canonicalPlus_valid_boxL_iff]
  have hw := canonicalPlus_world_of_hilbertL hL Formula.var
  rw [Formula.subst_id] at hw
  exact ⟨hw, hL⟩

private lemma canonicalPlus_valid_subst_of_hilbertCL {C : Set Condition} {ψ : Formula Pr}
    (h : HilbertCL C ψ) (σ : Pr → Formula Pr) :
    (plusWModel (canonicalLModel (Pr := Pr) C)).Valid (ψ.subst σ) := by
  let M₀ := plusWModel (canonicalLModel (Pr := Pr) C)
  induction h generalizing σ with
  | cpc hax =>
    rw [plusWModel_valid_iff_world, isAxiomCPC_iff] at *
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact plusWModel_world_of_evalWorldB _ σ rfl fun v => by
        simp only [evalWorldB]
        cases v pVar0 <;> cases v pVar1 <;> cases v pVar2 <;> rfl
  | boxLBase hax =>
    exact canonicalPlus_valid_boxL_of_hilbertL (HilbertL.us σ (HilbertL.base hax))
  | boxLCond hc hax =>
    exact canonicalPlus_valid_boxL_of_hilbertL (HilbertL.us σ (HilbertL.cond hc hax))
  | us τ _ ih =>
    rw [Formula.subst_subst]
    exact ih (fun p => (τ p).subst σ)
  | mp _ _ ih1 ih2 =>
    have h1 := (plusWModel_valid_iff_world _ _).mp (ih1 σ)
    have h2 := (plusWModel_valid_iff_world _ _).mp (ih2 σ)
    rw [Formula.subst_imp, plusWModel_world_imp_iff] at h1
    exact (plusWModel_valid_iff_world _ _).mpr (h1 h2)
  | boxLMp _ _ ih1 ih2 =>
    exact canonicalPlus_valid_boxL_of_hilbertL (HilbertL.mp
      ((canonicalPlus_valid_boxL_iff C _).mp (ih1 σ)).2
      ((canonicalPlus_valid_boxL_iff C _).mp (ih2 σ)).2)
  | boxLAdj _ _ ih1 ih2 =>
    exact canonicalPlus_valid_boxL_of_hilbertL (HilbertL.adj
      ((canonicalPlus_valid_boxL_iff C _).mp (ih1 σ)).2
      ((canonicalPlus_valid_boxL_iff C _).mp (ih2 σ)).2)
  | boxLAff _ _ ih1 ih2 =>
    exact canonicalPlus_valid_boxL_of_hilbertL (HilbertL.aff
      ((canonicalPlus_valid_boxL_iff C _).mp (ih1 σ)).2
      ((canonicalPlus_valid_boxL_iff C _).mp (ih2 σ)).2)
  | boxLCon _ ih =>
    exact canonicalPlus_valid_boxL_of_hilbertL
      (HilbertL.con ((canonicalPlus_valid_boxL_iff C _).mp (ih σ)).2)
  | boxLBoxLMon _ ih =>
    exact canonicalPlus_valid_boxL_of_hilbertL
      (HilbertL.boxLMon ((canonicalPlus_valid_boxL_iff C _).mp (ih σ)).2)
  | boxLBoxMon _ ih =>
    exact canonicalPlus_valid_boxL_of_hilbertL
      (HilbertL.boxMon ((canonicalPlus_valid_boxL_iff C _).mp (ih σ)).2)
  | boxLEr hc _ ih =>
    exact canonicalPlus_valid_boxL_of_hilbertL
      (HilbertL.er hc ((canonicalPlus_valid_boxL_iff C _).mp (ih σ)).2)
  | boxLNec hc _ ih =>
    exact canonicalPlus_valid_boxL_of_hilbertL
      (HilbertL.nec hc ((canonicalPlus_valid_boxL_iff C _).mp (ih σ)).2)
  | bridge _ ih =>
    have hsub := (wModel_valid_boxL_imp_iff M₀ _ _).mp (ih σ)
    rw [plusWModel_valid_iff_world, Formula.subst_imp, plusWModel_world_imp_iff]
    intro hw
    rw [Model.satisfies_def] at hw ⊢
    exact hsub hw

/-- Unconditional converse `□_L`-embedding: if `⊢_CL □_L φ`, then `⊢_L φ` for any modular
condition set `C`. -/
theorem hilbertL_of_hilbertCL_boxL {C : Set Condition} {φ : Formula Pr}
    (h : HilbertCL C (.boxL φ)) : HilbertL C φ := by
  have hv := canonicalPlus_valid_subst_of_hilbertCL h Formula.var
  rw [Formula.subst_id] at hv
  exact ((canonicalPlus_valid_boxL_iff C φ).mp hv).2

/-- Unconditional `□_L`-exactness between `HilbertL C` and `HilbertCL C`: `⊢_L φ ↔ ⊢_CL □_L φ`
for every modular condition set `C` and formula `φ`. -/
theorem hilbertL_iff_hilbertCL_boxL (C : Set Condition) (φ : Formula Pr) :
    HilbertL C φ ↔ HilbertCL C (.boxL φ) := by
  exact ⟨hilbertCL_boxL_of_hilbertL, hilbertL_of_hilbertCL_boxL⟩

/-- Whenever `(Nec)` is not in `C`, derivability of `□_L φ` in `HilbertCL C` implies derivability
of `φ` in `HilbertCL C`. -/
theorem hilbertCL_of_hilbertCL_boxL_no_nec {C : Set Condition} (hNec : .condNec ∉ C)
    {φ : Formula Pr} (h : HilbertCL C (.boxL φ)) : HilbertCL C φ := by
  exact hilbertCL_of_hilbertL_no_nec hNec (hilbertL_of_hilbertCL_boxL h)

/-- Failure of the converse of `□_L`-unboxing on `RM.C`: positive weakening `p → (q → p)` is
provable in `HilbertCL Condition.rmC`, whereas `□_L(p → (q → p))` is not. -/
theorem hilbertCL_imp_weakening_and_not_boxL_rmC :
    HilbertCL Condition.rmC (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) ∧
      ¬ HilbertCL Condition.rmC
          (.boxL (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0)))) := by
  obtain ⟨h1, h2⟩ := hilbertCL_imp_weakening_and_not_hilbertL_rmC (Pr := Pr)
  exact ⟨h1, mt (hilbertL_iff_hilbertCL_boxL _ _).mpr h2⟩

/-- Failure of the converse of Proposition 5.4(2) (`□_L`-unboxing) for every modular condition set
`C : Set Condition`: positive weakening `p → (q → p)` is provable in `HilbertCL C`, whereas
`□_L(p → (q → p))` is not. -/
theorem hilbertCL_imp_weakening_and_not_boxL (C : Set Condition) :
    HilbertCL C (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) ∧
      ¬ HilbertCL C
          (.boxL (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0)))) := by
  obtain ⟨h1, h2⟩ := hilbertCL_imp_weakening_and_not_hilbertL (Pr := Pr) C
  exact ⟨h1, mt (hilbertL_iff_hilbertCL_boxL _ _).mpr h2⟩

end BoxLExactness

/-! ### `CL`-Theories, Prime `CL`-Theories, and Maximal `CL`-Consistency -/

section TheoriesCL

variable {Pr : Type u} [Infinite Pr]

/-- The set `Th(CL)` of all formulas derivable in `HilbertCL C`. -/
def theoremsCL (C : Set Condition) : Set (Formula Pr) :=
  { φ | HilbertCL C φ }

/-- Definitional unfolding of `theoremsCL`. -/
lemma theoremsCL_def (C : Set Condition) :
    theoremsCL (Pr := Pr) C = { φ | HilbertCL C φ } := by rfl

/-- Membership characterization for `theoremsCL`. -/
@[simp, grind =] lemma mem_theoremsCL_iff (C : Set Condition) (φ : Formula Pr) :
    φ ∈ theoremsCL C ↔ HilbertCL C φ := by rfl

/-- A `CL`-theory is a set of formulas closed under binary conjunction and provable
`CL`-implications. -/
def IsTheoryCL (C : Set Condition) (Γ : Set (Formula Pr)) : Prop :=
  (∀ {φ ψ}, φ ∈ Γ → ψ ∈ Γ → .and φ ψ ∈ Γ) ∧
    (∀ {φ ψ}, φ ∈ Γ → HilbertCL C (.imp φ ψ) → ψ ∈ Γ)

/-- Definitional unfolding of `IsTheoryCL`. -/
lemma isTheoryCL_def (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsTheoryCL C Γ =
      ((∀ {φ ψ}, φ ∈ Γ → ψ ∈ Γ → .and φ ψ ∈ Γ) ∧
        (∀ {φ ψ}, φ ∈ Γ → HilbertCL C (.imp φ ψ) → ψ ∈ Γ)) := by rfl

/-- Characterization of `IsTheoryCL`. -/
@[simp, grind =] lemma isTheoryCL_iff (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsTheoryCL C Γ ↔
      (∀ {φ ψ}, φ ∈ Γ → ψ ∈ Γ → .and φ ψ ∈ Γ) ∧
        (∀ {φ ψ}, φ ∈ Γ → HilbertCL C (.imp φ ψ) → ψ ∈ Γ) := by rfl

/-- Closure of a `CL`-theory under binary conjunction. -/
lemma IsTheoryCL.and_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryCL C Γ) {φ ψ : Formula Pr} (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ) :
    .and φ ψ ∈ Γ := by
  exact hΓ.1 hφ hψ

/-- Closure of a `CL`-theory under provable `CL`-implication. -/
lemma IsTheoryCL.imp_closed {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryCL C Γ) {φ ψ : Formula Pr} (hφ : φ ∈ Γ) (himp : HilbertCL C (.imp φ ψ)) :
    ψ ∈ Γ := by
  exact hΓ.2 hφ himp

/-- Closure of a `CL`-theory under non-empty list conjunction `Formula.conjList1`. -/
lemma IsTheoryCL.conjList1_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryCL C Γ) {φ : Formula Pr} {l : List (Formula Pr)}
    (h : ∀ ψ ∈ φ :: l, ψ ∈ Γ) : Formula.conjList1 φ l ∈ Γ := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    exact hΓ.and_mem (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- A prime `CL`-theory is a `CL`-theory satisfying the disjunction property
`φ ∨ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ`. -/
def IsPrimeTheoryCL (C : Set Condition) (Γ : Set (Formula Pr)) : Prop :=
  IsTheoryCL C Γ ∧ ∀ {φ ψ}, .or φ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

/-- Definitional unfolding of `IsPrimeTheoryCL`. -/
lemma isPrimeTheoryCL_def (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsPrimeTheoryCL C Γ =
      (IsTheoryCL C Γ ∧ ∀ {φ ψ}, .or φ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) := by rfl

/-- Characterization of `IsPrimeTheoryCL`. -/
@[simp, grind =] lemma isPrimeTheoryCL_iff (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsPrimeTheoryCL C Γ ↔
      IsTheoryCL C Γ ∧ ∀ {φ ψ}, .or φ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ := by rfl

/-- Underlying `CL`-theory of a prime `CL`-theory. -/
lemma IsPrimeTheoryCL.isTheoryCL {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsPrimeTheoryCL C Γ) : IsTheoryCL C Γ := by
  exact hΓ.1

/-- Disjunction property of a prime `CL`-theory. -/
lemma IsPrimeTheoryCL.or_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsPrimeTheoryCL C Γ) {φ ψ : Formula Pr} (h : .or φ ψ ∈ Γ) :
    φ ∈ Γ ∨ ψ ∈ Γ := by
  exact hΓ.2 h

/-- Non-empty list disjunction property of a prime `CL`-theory: if `Formula.disjList1 φ l ∈ Γ`,
some member of `φ :: l` lies in `Γ`. -/
lemma IsPrimeTheoryCL.disjList1_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsPrimeTheoryCL C Γ) {φ : Formula Pr} {l : List (Formula Pr)}
    (h : Formula.disjList1 φ l ∈ Γ) : ∃ ψ ∈ φ :: l, ψ ∈ Γ := by
  induction l generalizing φ with
  | nil => exact ⟨φ, List.mem_cons_self, h⟩
  | cons χ t ih =>
    rw [Formula.disjList1_cons] at h
    rcases hΓ.or_mem h with hφ | htail
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hψΓ⟩ := ih htail
      exact ⟨ψ, List.mem_cons_of_mem φ hψ, hψΓ⟩

/-- A maximal `CL`-consistent theory is a proper `CL`-theory that has no proper `CL`-theory
strictly extending it. -/
def IsMaxConsistentCL (C : Set Condition) (Γ : Set (Formula Pr)) : Prop :=
  IsTheoryCL C Γ ∧ IsProperTheory Γ ∧ ∀ Δ, IsTheoryCL C Δ → Γ ⊂ Δ → ¬ IsProperTheory Δ

/-- Definitional unfolding of `IsMaxConsistentCL`. -/
lemma isMaxConsistentCL_def (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsMaxConsistentCL C Γ =
      (IsTheoryCL C Γ ∧ IsProperTheory Γ ∧
        ∀ Δ, IsTheoryCL C Δ → Γ ⊂ Δ → ¬ IsProperTheory Δ) := by rfl

/-- Characterization of `IsMaxConsistentCL`. -/
@[simp, grind =] lemma isMaxConsistentCL_iff (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsMaxConsistentCL C Γ ↔
      IsTheoryCL C Γ ∧ IsProperTheory Γ ∧
        ∀ Δ, IsTheoryCL C Δ → Γ ⊂ Δ → ¬ IsProperTheory Δ := by rfl

/-- The set `theoremsCL C` of `CL`-theorems forms a `CL`-theory. -/
lemma isTheoryCL_theoremsCL (C : Set Condition) : IsTheoryCL C (theoremsCL (Pr := Pr) C) := by
  exact ⟨fun h1 h2 => hilbertCL_and_intro h1 h2, fun h1 himp => HilbertCL.mp himp h1⟩

/-- Every `CL`-theory is an `L`-theory. -/
theorem IsTheoryCL.isTheoryL {C : Set Condition} {Γ : Set (Formula Pr)}
    (h : IsTheoryCL C Γ) : IsTheoryL C Γ := by
  rw [isTheoryL_iff]
  exact ⟨fun h1 h2 => h.and_mem h1 h2,
    fun h1 himp => h.imp_closed h1 (hilbertCL_imp_of_hilbertL_imp himp)⟩

/-- Every prime `CL`-theory is a prime `L`-theory. -/
theorem IsPrimeTheoryCL.isPrimeTheoryL {C : Set Condition} {Γ : Set (Formula Pr)}
    (h : IsPrimeTheoryCL C Γ) : IsPrimeTheoryL C Γ := by
  rw [isPrimeTheoryL_iff]
  exact ⟨h.isTheoryCL.isTheoryL, fun hor => h.or_mem hor⟩

/-! ### `CL`-Independence and the Classical Prime Extension Theorem -/

/-- A pair `(Γ, Δ)` of formula sets is `CL`-independent iff no non-empty finite conjunction of
elements from `Γ` provably implies a non-empty finite disjunction of elements from `Δ` in
`HilbertCL C`. -/
def IndependentCL (C : Set Condition) (Γ Δ : Set (Formula Pr)) : Prop :=
  ¬ ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
      (ψ : Formula Pr) (l₂ : List (Formula Pr)),
      (∀ α ∈ φ :: l₁, α ∈ Γ) ∧ (∀ β ∈ ψ :: l₂, β ∈ Δ) ∧
      HilbertCL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂))

/-- Definitional unfolding of `IndependentCL`. -/
lemma independentCL_def (C : Set Condition) (Γ Δ : Set (Formula Pr)) :
    IndependentCL C Γ Δ =
      (¬ ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
          (ψ : Formula Pr) (l₂ : List (Formula Pr)),
          (∀ α ∈ φ :: l₁, α ∈ Γ) ∧ (∀ β ∈ ψ :: l₂, β ∈ Δ) ∧
          HilbertCL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂))) := by rfl

/-- Characterization of `IndependentCL`. -/
@[simp, grind =] lemma independentCL_iff (C : Set Condition) (Γ Δ : Set (Formula Pr)) :
    IndependentCL C Γ Δ ↔
      ¬ ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
          (ψ : Formula Pr) (l₂ : List (Formula Pr)),
          (∀ α ∈ φ :: l₁, α ∈ Γ) ∧ (∀ β ∈ ψ :: l₂, β ∈ Δ) ∧
          HilbertCL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂)) := by rfl

private lemma exists_nodup_cons_of_nonempty {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    ∃ (x : α) (l : List α), (x :: l).Nodup ∧ ∀ a, a ∈ x :: l ↔ a ∈ s := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert x t hxt ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨y, l, hnodup, hmem⟩ := ih ht
      refine ⟨x, y :: l, List.nodup_cons.mpr ⟨fun hx => hxt ((hmem x).mp hx), hnodup⟩, ?_⟩
      intro a
      rw [List.mem_cons, hmem, Finset.mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨x, [], List.nodup_singleton x, fun a => by simp⟩

/-- Equivalence between `IndependentCL C Γ Δ` and the non-existence of non-empty `Finset` subsets
`Γ' ⊆ Γ` and `Δ' ⊆ Δ` with duplicate-free list enumerations `φ :: l₁` of `Γ'` and `ψ :: l₂` of
`Δ'` satisfying `⊢_CL ⋀(φ :: l₁) → ⋁(ψ :: l₂)`. -/
theorem independentCL_iff_finset (C : Set Condition) (Γ Δ : Set (Formula Pr)) :
    IndependentCL C Γ Δ ↔
      ¬ ∃ (Γ' Δ' : Finset (Formula Pr)),
        Γ'.Nonempty ∧ Δ'.Nonempty ∧
        (↑Γ' : Set (Formula Pr)) ⊆ Γ ∧ (↑Δ' : Set (Formula Pr)) ⊆ Δ ∧
        ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
          (ψ : Formula Pr) (l₂ : List (Formula Pr)),
          (φ :: l₁).Nodup ∧ (∀ α, α ∈ φ :: l₁ ↔ α ∈ Γ') ∧
          (ψ :: l₂).Nodup ∧ (∀ β, β ∈ ψ :: l₂ ↔ β ∈ Δ') ∧
          HilbertCL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂)) := by
  classical
  rw [independentCL_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨φ, l₁, ψ, l₂, hΓ, hΔ, hprov⟩
    let Γ' : Finset (Formula Pr) := (φ :: l₁).toFinset
    let Δ' : Finset (Formula Pr) := (ψ :: l₂).toFinset
    have hΓ_ne : Γ'.Nonempty := ⟨φ, List.mem_toFinset.mpr List.mem_cons_self⟩
    have hΔ_ne : Δ'.Nonempty := ⟨ψ, List.mem_toFinset.mpr List.mem_cons_self⟩
    obtain ⟨φ', l₁', hnd₁, hmem₁⟩ := exists_nodup_cons_of_nonempty hΓ_ne
    obtain ⟨ψ', l₂', hnd₂, hmem₂⟩ := exists_nodup_cons_of_nonempty hΔ_ne
    refine ⟨Γ', Δ', hΓ_ne, hΔ_ne,
      fun α hα => hΓ α (List.mem_toFinset.mp hα),
      fun β hβ => hΔ β (List.mem_toFinset.mp hβ),
      φ', l₁', ψ', l₂', hnd₁, hmem₁, hnd₂, hmem₂, ?_⟩
    have hleft : HilbertCL C (.imp (Formula.conjList1 φ' l₁') (Formula.conjList1 φ l₁)) :=
      hilbertCL_imp_conjList1 fun α hα => hilbertCL_conjList1_imp_mem <|
        (hmem₁ α).mpr (List.mem_toFinset.mpr hα)
    have hright : HilbertCL C (.imp (Formula.disjList1 ψ l₂) (Formula.disjList1 ψ' l₂')) :=
      hilbertCL_disjList1_imp fun β hβ => hilbertCL_mem_imp_disjList1 <|
        (hmem₂ β).mpr (List.mem_toFinset.mpr hβ)
    exact hilbertCL_imp_trans hleft (hilbertCL_imp_trans hprov hright)
  · rintro ⟨Γ', Δ', _, _, hΓ', hΔ', φ, l₁, ψ, l₂, _, hmemΓ, _, hmemΔ, hprov⟩
    exact ⟨φ, l₁, ψ, l₂, fun α hα => hΓ' ((hmemΓ α).mp hα),
      fun β hβ => hΔ' ((hmemΔ β).mp hβ), hprov⟩

private lemma chain_mem_of_forall_mem_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) {x : α} {l : List α}
    (hmem : ∀ a ∈ x :: l, a ∈ ⋃₀ c) : ∃ s ∈ c, ∀ a ∈ x :: l, a ∈ s := by
  induction l generalizing x with
  | nil =>
    obtain ⟨s, hsc, hxs⟩ := Set.mem_sUnion.mp (hmem x List.mem_cons_self)
    exact ⟨s, hsc, fun a ha => by rw [List.mem_singleton] at ha; exact ha ▸ hxs⟩
  | cons y t ih =>
    obtain ⟨s₁, hs₁, hxs₁⟩ := Set.mem_sUnion.mp (hmem x List.mem_cons_self)
    obtain ⟨s₂, hs₂, hts₂⟩ := ih fun a ha => hmem a (List.mem_cons_of_mem x ha)
    rcases hc.total hs₁ hs₂ with h12 | h21
    · exact ⟨s₂, hs₂, fun a ha =>
        (List.mem_cons.mp ha).elim (fun h => h ▸ h12 hxs₁) (hts₂ a)⟩
    · exact ⟨s₁, hs₁, fun a ha =>
        (List.mem_cons.mp ha).elim (fun h => h ▸ hxs₁) fun hat => h21 (hts₂ a hat)⟩

private lemma mem_of_mem_filter_insert {α : Type*} [DecidableEq α] {Θ : Set α} {χ z : α}
    {l : List α} (hl : ∀ x ∈ l, x ∈ insert χ Θ)
    (hz : z ∈ l.filter (fun x => decide (x ≠ χ))) : z ∈ Θ := by
  obtain ⟨hz₁, hzne⟩ := List.mem_filter.mp hz
  exact (Set.mem_insert_iff.mp (hl z hz₁)).resolve_left (of_decide_eq_true hzne)

/-- Classical prime extension (Lindenbaum) theorem: if `(Γ, Δ)` is `CL`-independent and both `Γ`
and `Δ` are non-empty, there exists a non-empty proper prime `CL`-theory `Θ` extending `Γ` and
disjoint from `Δ`. -/
theorem extension_CL {C : Set Condition} {Γ Δ : Set (Formula Pr)}
    (hind : IndependentCL C Γ Δ) (hΓ : Γ.Nonempty) (hΔ : Δ.Nonempty) :
    ∃ Θ : Set (Formula Pr),
      Θ.Nonempty ∧ IsProperTheory Θ ∧ IsPrimeTheoryCL C Θ ∧ Γ ⊆ Θ ∧ Disjoint Δ Θ := by
  classical
  let S : Set (Set (Formula Pr)) := { Θ | Γ ⊆ Θ ∧ IndependentCL C Θ Δ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨Set.Subset.trans (hcS hs₀).1 (Set.subset_sUnion_of_mem hs₀), ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro ⟨φ, l₁, ψ, l₂, h₁, h₂, hprov⟩
    obtain ⟨s, hsc, hs_mem⟩ := chain_mem_of_forall_mem_sUnion hc h₁
    exact (hcS hsc).2 ⟨φ, l₁, ψ, l₂, hs_mem, h₂, hprov⟩
  obtain ⟨Θ, hΓΘ, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hind⟩
  have hΘind : IndependentCL C Θ Δ := hmax.prop.2
  have hnot_ind_insert : ∀ {χ : Formula Pr}, χ ∉ Θ → ¬ IndependentCL C (insert χ Θ) Δ := by
    intro χ hχ hind_ins
    have hinsS : insert χ Θ ∈ S := ⟨Set.Subset.trans hΓΘ (Set.subset_insert χ Θ), hind_ins⟩
    exact hχ (hmax.le_of_ge hinsS (Set.subset_insert χ Θ) (Set.mem_insert χ Θ))
  have hdisj : Disjoint Δ Θ := Set.disjoint_left.mpr fun δ hδΔ hδΘ =>
    hΘind ⟨δ, [], δ, [],
      fun α hα => by rw [List.mem_singleton] at hα; exact hα ▸ hδΘ,
      fun β hβ => by rw [List.mem_singleton] at hβ; exact hβ ▸ hδΔ,
      hilbertCL_imp_refl C δ⟩
  have hprop : IsProperTheory Θ := by
    rw [isProperTheory_iff]
    intro huniv
    obtain ⟨δ, hδ⟩ := hΔ
    exact Set.disjoint_left.mp hdisj hδ (huniv ▸ Set.mem_univ δ)
  have himp_closed : ∀ {φ ψ : Formula Pr}, φ ∈ Θ → HilbertCL C (.imp φ ψ) → ψ ∈ Θ := by
    intro φ ψ hφ himp
    by_contra hψ
    obtain ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩ :=
      not_not.mp ((independentCL_iff C (insert ψ Θ) Δ).mp.mt (hnot_ind_insert hψ))
    let l' : List (Formula Pr) := (α :: l₁).filter (fun x => decide (x ≠ ψ))
    have hl'_mem : ∀ z ∈ φ :: l', z ∈ Θ := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ hφ) (mem_of_mem_filter_insert h₁)
    have hconj_imp : HilbertCL C (.imp (Formula.conjList1 φ l') (Formula.conjList1 α l₁)) :=
      hilbertCL_imp_conjList1 fun x hx =>
        if hxψ : x = ψ then
          hxψ ▸ hilbertCL_imp_trans (hilbertCL_conjList1_imp_mem List.mem_cons_self) himp
        else
          hilbertCL_conjList1_imp_mem (List.mem_cons_of_mem φ
            (List.mem_filter.mpr ⟨hx, decide_eq_true hxψ⟩))
    exact hΘind ⟨φ, l', β, l₂, hl'_mem, h₂, hilbertCL_imp_trans hconj_imp hprov⟩
  have hand_mem : ∀ {φ ψ : Formula Pr}, φ ∈ Θ → ψ ∈ Θ → .and φ ψ ∈ Θ := by
    intro φ ψ hφ hψ
    by_contra hand
    obtain ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩ :=
      not_not.mp ((independentCL_iff C (insert (.and φ ψ) Θ) Δ).mp.mt (hnot_ind_insert hand))
    let l' : List (Formula Pr) := ψ :: (α :: l₁).filter (fun x => decide (x ≠ .and φ ψ))
    have hl'_mem : ∀ z ∈ φ :: l', z ∈ Θ := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ hφ) fun hz' =>
        (List.mem_cons.mp hz').elim (fun h => h ▸ hψ) (mem_of_mem_filter_insert h₁)
    have hconj_imp : HilbertCL C (.imp (Formula.conjList1 φ l') (Formula.conjList1 α l₁)) :=
      hilbertCL_imp_conjList1 fun x hx =>
        if hxe : x = .and φ ψ then
          hxe ▸ hilbertCL_imp_and (hilbertCL_conjList1_imp_mem List.mem_cons_self)
            (hilbertCL_conjList1_imp_mem (List.mem_cons_of_mem φ List.mem_cons_self))
        else
          hilbertCL_conjList1_imp_mem (List.mem_cons_of_mem φ (List.mem_cons_of_mem ψ
            (List.mem_filter.mpr ⟨hx, decide_eq_true hxe⟩)))
    exact hΘind ⟨φ, l', β, l₂, hl'_mem, h₂, hilbertCL_imp_trans hconj_imp hprov⟩
  have hor_mem : ∀ {φ ψ : Formula Pr}, .or φ ψ ∈ Θ → φ ∈ Θ ∨ ψ ∈ Θ := by
    intro φ ψ hor
    by_contra hnor
    push Not at hnor
    obtain ⟨hφ, hψ⟩ := hnor
    obtain ⟨α₁, l₁, β₁, d₁, h₁₁, h₁₂, hprov₁⟩ :=
      not_not.mp ((independentCL_iff C (insert φ Θ) Δ).mp.mt (hnot_ind_insert hφ))
    obtain ⟨α₂, l₂, β₂, d₂, h₂₁, h₂₂, hprov₂⟩ :=
      not_not.mp ((independentCL_iff C (insert ψ Θ) Δ).mp.mt (hnot_ind_insert hψ))
    let f₁ : List (Formula Pr) := (α₁ :: l₁).filter (fun x => decide (x ≠ φ))
    let f₂ : List (Formula Pr) := (α₂ :: l₂).filter (fun x => decide (x ≠ ψ))
    let rest : List (Formula Pr) := f₁ ++ f₂
    let σ : Formula Pr := Formula.conjList1 (.or φ ψ) rest
    let δ : Formula Pr := Formula.disjList1 β₁ (d₁ ++ β₂ :: d₂)
    have hrest_mem : ∀ z ∈ (.or φ ψ) :: rest, z ∈ Θ := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ hor) fun hz' =>
        (List.mem_append.mp hz').elim (mem_of_mem_filter_insert h₁₁)
          (mem_of_mem_filter_insert h₂₁)
    have hδ_mem : ∀ y ∈ β₁ :: (d₁ ++ β₂ :: d₂), y ∈ Δ := fun y hy =>
      (List.mem_cons.mp hy).elim (fun h => h ▸ h₁₂ β₁ List.mem_cons_self) fun hy' =>
        (List.mem_append.mp hy').elim (fun hyd₁ => h₁₂ y (List.mem_cons_of_mem β₁ hyd₁))
          (h₂₂ y)
    have hleft₁ : HilbertCL C (.imp (.and σ φ) (Formula.conjList1 α₁ l₁)) := by
      refine hilbertCL_imp_conjList1 fun x hx => ?_
      by_cases hxφ : x = φ
      · subst hxφ; exact hilbertCL_and_right C σ x
      · have hxf₁ : x ∈ f₁ := List.mem_filter.mpr ⟨hx, decide_eq_true hxφ⟩
        refine hilbertCL_imp_trans (hilbertCL_and_left C σ φ) (hilbertCL_conjList1_imp_mem ?_)
        exact List.mem_cons_of_mem (.or φ ψ) (List.mem_append_left f₂ hxf₁)
    have hleft₂ : HilbertCL C (.imp (.and σ ψ) (Formula.conjList1 α₂ l₂)) := by
      refine hilbertCL_imp_conjList1 fun x hx => ?_
      by_cases hxψ : x = ψ
      · subst hxψ; exact hilbertCL_and_right C σ x
      · have hxf₂ : x ∈ f₂ := List.mem_filter.mpr ⟨hx, decide_eq_true hxψ⟩
        refine hilbertCL_imp_trans (hilbertCL_and_left C σ ψ) (hilbertCL_conjList1_imp_mem ?_)
        exact List.mem_cons_of_mem (.or φ ψ) (List.mem_append_right f₁ hxf₂)
    have hjoin := hilbertCL_imp_of_hilbertL_imp (hilbertL_or_disjList1_imp_append C β₁ d₁ β₂ d₂)
    have hbranch₁ : HilbertCL C (.imp (.and σ φ) δ) :=
      hilbertCL_imp_trans hleft₁ (hilbertCL_imp_trans hprov₁
        (hilbertCL_imp_trans
          (hilbertCL_or_left C (Formula.disjList1 β₁ d₁) (Formula.disjList1 β₂ d₂)) hjoin))
    have hbranch₂ : HilbertCL C (.imp (.and σ ψ) δ) :=
      hilbertCL_imp_trans hleft₂ (hilbertCL_imp_trans hprov₂
        (hilbertCL_imp_trans
          (hilbertCL_or_right C (Formula.disjList1 β₁ d₁) (Formula.disjList1 β₂ d₂)) hjoin))
    have hσ_or : HilbertCL C (.imp σ (.or (.and σ φ) (.and σ ψ))) :=
      hilbertCL_imp_trans
        (hilbertCL_imp_and (hilbertCL_imp_refl C σ)
          (hilbertCL_conjList1_imp_mem List.mem_cons_self))
        (hilbertCL_imp_of_hilbertL_imp (hilbertL_and_distrib_or C σ φ ψ))
    exact hΘind ⟨.or φ ψ, rest, β₁, d₁ ++ β₂ :: d₂, hrest_mem, hδ_mem,
      hilbertCL_imp_trans hσ_or (hilbertCL_or_imp hbranch₁ hbranch₂)⟩
  exact ⟨Θ, hΓ.mono hΓΘ, hprop, ⟨⟨hand_mem, himp_closed⟩, hor_mem⟩, hΓΘ, hdisj⟩

/-- Intersection-form statement of `extension_CL`: if `(Γ, Δ)` is `CL`-independent and both `Γ`
and `Δ` are non-empty, there exists a non-empty proper prime `CL`-theory `Θ` with `Γ ⊆ Θ` and
`Δ ∩ Θ = ∅`. -/
theorem extension_CL_inter_eq_empty {C : Set Condition} {Γ Δ : Set (Formula Pr)}
    (hind : IndependentCL C Γ Δ) (hΓ : Γ.Nonempty) (hΔ : Δ.Nonempty) :
    ∃ Θ : Set (Formula Pr),
      Θ.Nonempty ∧ IsProperTheory Θ ∧ IsPrimeTheoryCL C Θ ∧ Γ ⊆ Θ ∧ Δ ∩ Θ = ∅ := by
  obtain ⟨Θ, hne, hprop, hprime, hsub, hdisj⟩ := extension_CL hind hΓ hΔ
  exact ⟨Θ, hne, hprop, hprime, hsub, Set.disjoint_iff_inter_eq_empty.mp hdisj⟩

private lemma independentCL_singleton_of_isTheoryCL {C : Set Condition}
    {Γ : Set (Formula Pr)} (hΓ : IsTheoryCL C Γ) {φ : Formula Pr} (hφ : φ ∉ Γ) :
    IndependentCL C Γ {φ} := by
  rintro ⟨α, l₁, β, l₂, hα, hβ, hprov⟩
  have hconj : Formula.conjList1 α l₁ ∈ Γ := hΓ.conjList1_mem hα
  have hdisj : Formula.disjList1 β l₂ ∈ Γ := hΓ.imp_closed hconj hprov
  have himp : HilbertCL C (.imp (Formula.disjList1 β l₂) φ) :=
    hilbertCL_disjList1_imp fun χ hχ => by
      obtain rfl : χ = φ := Set.mem_singleton_iff.mp (hβ χ hχ)
      exact hilbertCL_imp_refl C χ
  exact hφ (hΓ.imp_closed hdisj himp)

/-- If `φ` is not derivable in `HilbertCL C`, then `(theoremsCL C, {φ})` is `CL`-independent. -/
lemma independentCL_theoremsCL_singleton {C : Set Condition} {φ : Formula Pr}
    (h : ¬ HilbertCL C φ) : IndependentCL C (theoremsCL C) {φ} := by
  exact independentCL_singleton_of_isTheoryCL (isTheoryCL_theoremsCL C) h

/-! ### Theorem Inclusion, Negation Completeness, and Maximal `CL`-Consistency -/

private lemma hilbertCL_taut {C : Set Condition} {φ : Formula Pr}
    (h : ∀ v : Formula Pr → Bool, evalClassical v φ = true) : HilbertCL C φ :=
  hilbertCL_of_isClassicalTautology C ((isClassicalTautology_iff φ).mpr h)

private lemma hilbertCL_contradiction_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertCL C (.imp (.and φ (.neg φ)) ψ) := by
  refine hilbertCL_taut fun v => ?_
  simp only [evalClassical_imp, evalClassical_and, evalClassical_neg]
  cases evalClassical v φ <;> cases evalClassical v ψ <;> rfl

/-- Every non-empty `CL`-theory contains all theorems of `HilbertCL C`. -/
theorem theoremsCL_subset_of_nonempty_isTheoryCL {C : Set Condition} {Γ : Set (Formula Pr)}
    (hne : Γ.Nonempty) (hth : IsTheoryCL C Γ) : theoremsCL C ⊆ Γ := by
  obtain ⟨α, hα⟩ := hne
  intro φ hφ
  rw [mem_theoremsCL_iff] at hφ
  have hk : HilbertCL C (.imp φ (.imp α φ)) :=
    hilbertCL_taut fun v => by
      simp only [evalClassical_imp]
      cases evalClassical v φ <;> cases evalClassical v α <;> rfl
  exact hth.imp_closed hα (HilbertCL.mp hk hφ)

/-- In any non-empty proper prime `CL`-theory `Γ`, `¬φ ∉ Γ` iff `φ ∈ Γ`. -/
theorem neg_not_mem_iff_mem_of_primeTheoryCL {C : Set Condition} {Γ : Set (Formula Pr)}
    (hne : Γ.Nonempty) (hprop : IsProperTheory Γ) (hprime : IsPrimeTheoryCL C Γ)
    (φ : Formula Pr) : .neg φ ∉ Γ ↔ φ ∈ Γ := by
  constructor
  · intro hnφ
    have hem : .or φ (.neg φ) ∈ Γ :=
      theoremsCL_subset_of_nonempty_isTheoryCL hne hprime.isTheoryCL
        (hilbertCL_excluded_middle C φ)
    exact (hprime.or_mem hem).resolve_right hnφ
  · intro hφ hnφ
    have hbot : .and φ (.neg φ) ∈ Γ := hprime.isTheoryCL.and_mem hφ hnφ
    apply (isProperTheory_iff Γ).mp hprop
    exact Set.eq_univ_of_forall fun ψ =>
      hprime.isTheoryCL.imp_closed hbot (hilbertCL_contradiction_imp C φ ψ)

/-- Equivalence between non-empty proper prime `CL`-theories and maximal `CL`-consistent
theories. -/
theorem isPrimeTheoryCL_iff_isMaxConsistentCL {C : Set Condition} (Γ : Set (Formula Pr)) :
    (Γ.Nonempty ∧ IsProperTheory Γ ∧ IsPrimeTheoryCL C Γ) ↔ IsMaxConsistentCL C Γ := by
  constructor
  · rintro ⟨hne, hprop, hprime⟩
    refine ⟨hprime.isTheoryCL, hprop, fun Δ hΔ hssub hpropΔ => ?_⟩
    obtain ⟨φ, hφΔ, hφΓ⟩ := Set.exists_of_ssubset hssub
    have hnφΓ : .neg φ ∈ Γ := by
      by_contra hnφ
      exact hφΓ ((neg_not_mem_iff_mem_of_primeTheoryCL hne hprop hprime φ).mp hnφ)
    have hbot : .and φ (.neg φ) ∈ Δ := hΔ.and_mem hφΔ (hssub.subset hnφΓ)
    apply (isProperTheory_iff Δ).mp hpropΔ
    exact Set.eq_univ_of_forall fun ψ => hΔ.imp_closed hbot (hilbertCL_contradiction_imp C φ ψ)
  · rintro ⟨hth, hprop, hmax⟩
    have hne : Γ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      let Δ := theoremsCL (Pr := Pr) C
      have hssub : Γ ⊂ Δ := by
        rw [hemp]
        exact ⟨Set.empty_subset _, fun hsub => hsub (hilbertCL_imp_refl C (.var (pVar0 : Pr)))⟩
      have hpropΔ : IsProperTheory Δ := by
        rw [isProperTheory_iff]
        intro huniv
        have hmem : .var (pVar0 : Pr) ∈ Δ := huniv.symm ▸ Set.mem_univ _
        exact not_hilbertCL_var C (pVar0 : Pr) ((mem_theoremsCL_iff C _).mp hmem)
      exact hmax Δ (isTheoryCL_theoremsCL C) hssub hpropΔ
    refine ⟨hne, hprop, hth, fun {φ ψ} hor => ?_⟩
    by_contra hnor
    push Not at hnor
    obtain ⟨hφ, hψ⟩ := hnor
    obtain ⟨γ₀, hγ₀⟩ := hne
    let gen : Formula Pr → Set (Formula Pr) :=
      fun α => { χ | ∃ γ ∈ Γ, HilbertCL C (.imp (.and γ α) χ) }
    have hgen_univ : ∀ {α : Formula Pr}, α ∉ Γ → gen α = Set.univ := by
      intro α hα
      have hth_gen : IsTheoryCL C (gen α) := by
        refine ⟨fun {x y} ⟨γ₁, hγ₁, hx⟩ ⟨γ₂, hγ₂, hy⟩ => ?_,
          fun {x y} ⟨γ, hγ, hx⟩ hxy => ⟨γ, hγ, hilbertCL_imp_trans hx hxy⟩⟩
        have hl₁ : HilbertCL C (.imp (.and (.and γ₁ γ₂) α) (.and γ₁ α)) :=
          hilbertCL_taut fun v => by
            simp only [evalClassical_imp, evalClassical_and]
            cases evalClassical v γ₁ <;> cases evalClassical v γ₂ <;>
              cases evalClassical v α <;> rfl
        have hl₂ : HilbertCL C (.imp (.and (.and γ₁ γ₂) α) (.and γ₂ α)) :=
          hilbertCL_taut fun v => by
            simp only [evalClassical_imp, evalClassical_and]
            cases evalClassical v γ₁ <;> cases evalClassical v γ₂ <;>
              cases evalClassical v α <;> rfl
        exact ⟨.and γ₁ γ₂, hth.and_mem hγ₁ hγ₂,
          hilbertCL_imp_and (hilbertCL_imp_trans hl₁ hx) (hilbertCL_imp_trans hl₂ hy)⟩
      have hsub : Γ ⊆ gen α := fun χ hχ => ⟨χ, hχ, hilbertCL_and_left C χ α⟩
      have hα_gen : α ∈ gen α := ⟨γ₀, hγ₀, hilbertCL_and_right C γ₀ α⟩
      have hssub : Γ ⊂ gen α := ⟨hsub, fun h => hα (h hα_gen)⟩
      by_contra hne_univ
      exact hmax (gen α) hth_gen hssub ((isProperTheory_iff (gen α)).mpr hne_univ)
    have hδ_ex : ∃ δ, δ ∉ Γ := by
      by_contra h_all
      push Not at h_all
      exact (isProperTheory_iff Γ).mp hprop (Set.eq_univ_of_forall h_all)
    obtain ⟨δ, hδ⟩ := hδ_ex
    obtain ⟨γ₁, hγ₁, hp₁⟩ : δ ∈ gen φ := hgen_univ hφ ▸ Set.mem_univ δ
    obtain ⟨γ₂, hγ₂, hp₂⟩ : δ ∈ gen ψ := hgen_univ hψ ▸ Set.mem_univ δ
    have hmem : .and (.and γ₁ γ₂) (.or φ ψ) ∈ Γ :=
      hth.and_mem (hth.and_mem hγ₁ hγ₂) hor
    have hdist : HilbertCL C
        (.imp (.and (.and γ₁ γ₂) (.or φ ψ)) (.or (.and γ₁ φ) (.and γ₂ ψ))) :=
      hilbertCL_taut fun v => by
        simp only [evalClassical_imp, evalClassical_and, evalClassical_or]
        cases evalClassical v γ₁ <;> cases evalClassical v γ₂ <;>
          cases evalClassical v φ <;> cases evalClassical v ψ <;> rfl
    exact hδ (hth.imp_closed hmem (hilbertCL_imp_trans hdist (hilbertCL_or_imp hp₁ hp₂)))

end TheoriesCL

end Papers.arxiv_2206_03109
