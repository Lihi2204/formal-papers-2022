module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Figallo-Orellano, Juan Sebastian
   Slagter, "Paraconsistent models of Zermelo-Fraenkel set theory", arXiv:2210.08070,
   https://arxiv.org/abs/2210.08070, DOI: https://doi.org/10.1215/00294527-2025-0022. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_08070.LeibnizModels
public import Mathlib.Order.Antichain

import Mathlib.Data.Set.Finite.Basic

/-!
# Mixtures, Refinability, Substructure Absoluteness, and Ground Check Names

This module formalizes the pre-axiom machinery of Fidel-structure-valued set models under standard
Lean axioms: the Bell-style mixture $\Sigma_{i \in I} a_i \cdot u_i$ (`paperMix`) and
Compatibility Mixing Lemma (`le_hvEq_paperMix`), antichain vs. pairwise-disjoint refinability with
the `LambdaFrame` Witness Theorem counterexample (`lambdaFrame_witness_erratum`) and repaired
Witness Theorem (`witness_theorem_of_isRefinable`), complete $C_\omega$-substructure absoluteness
(`eval_map_hvMap_of_isRestricted`, `eval_restricted_negFree_hvMap`), and ground check absoluteness
(`models_bool_iff_holdsZF_of_isNegFree`, `models_checkZF_iff_holdsZF_of_isRestricted`,
`tecnico_i`–`tecnico_iv_restricted`).

## Main declarations

- `paperMix`, `le_hvEq_paperMix`, `le_eval_eq_paperMix`, `compat_of_pairwise_disjoint`,
  `hvEq_paperMix_mix_eq_top`.
- `IsAntichainRefinable`, `isAntichainRefinable_of_isRefinable`, `isAntichainRefinable_of_finite`,
  `LambdaFrame`, `isAntichainRefinable_lambdaFrame`, `not_isRefinable_lambdaFrame`,
  `lambdaFrame_witness_erratum`, `witness_theorem_of_isRefinable`,
  `witness_theorem_of_completeBooleanAlgebra`, `witness_theorem_of_finite_linearOrder`.
- `IsCompleteSubstructure`, `hvMap_injective`, `eval_map_hvMap_of_isRestricted`,
  `eval_map_hvMap_of_isRestricted_zero`, `eval_restricted_negFree_hvMap`,
  `IsCompleteSubstructure.models_restricted_negFree_iff`.
- `isCompleteSubstructure_boolean_bool`, `checkZF_eq_hvMap_bool`,
  `models_bool_iff_holdsZF_of_isNegFree`, `models_checkZF_iff_holdsZF_of_isRestricted`,
  `models_checkZF_iff_holdsZF0_of_isRestricted`, `tecnico_i`, `tecnico_ii_mem`, `tecnico_ii_eq`,
  `tecnico_iii`, `tecnico_iv_bool`, `tecnico_iv_restricted`.

## Source correspondence

Anchors in `main.tex` (Section 5, lines 518–573):
- Lines 518–526: `paperMix`, `le_hvEq_paperMix`, `le_eval_eq_paperMix`,
  `hvEq_paperMix_mix_eq_top`.
- Lines 529–536: `IsAntichainRefinable`, `LambdaFrame`, `lambdaFrame_witness_erratum`,
  `witness_theorem_of_isRefinable`, `models_ex_iff_exists_models_of_isRefinable`.
- Lines 542–552: `IsCompleteSubstructure`, `hvMap_injective`, `eval_map_hvMap_of_isRestricted`,
  `eval_restricted_negFree_hvMap`, `IsCompleteSubstructure.models_restricted_negFree_iff`.
- Lemma 5.6 (lines 556–570): `isCompleteSubstructure_boolean_bool`,
  `checkZF_eq_hvMap_bool`, `models_bool_iff_holdsZF_of_isNegFree`,
  `models_checkZF_iff_holdsZF_of_isRestricted`, `tecnico_i`, `tecnico_ii_mem`, `tecnico_ii_eq`,
  `tecnico_iii`, `tecnico_iv_bool`, `tecnico_iv_restricted`.
-/

universe u v w

public section
namespace Papers.arxiv_2210_08070
open Order Paraconsistent Forcing Forcing.BVSet SetFormula

/-! ### Bell-Style Mixture $\Sigma_{i \in I} a_i \cdot u_i$ and Compatibility Mixing Lemma -/

/-- The mixture $\Sigma_{i \in I} a_i \cdot u_i$ of `u : I → BVSet.{u, v} A` weighted by
`a : I → A`, with domain `Σ i : I, (u i).dom`, constituent `(u p.1).elem p.2`, and weight
$\bigvee_{k \in I} a_k \wedge ||x \in u_k||$. -/
@[expose] def paperMix {A : Type v} [Order.Frame A] {I : Type u}
    (a : I → A) (u : I → BVSet.{u, v} A) : BVSet.{u, v} A :=
  ⟨Σ i : I, (u i).dom, fun p ↦ (u p.1).elem p.2,
    fun p ↦ ⨆ k : I, a k ⊓ BVSet.hvMem ((u p.1).elem p.2) (u k)⟩

theorem paperMix_def {A : Type v} [Order.Frame A] {I : Type u}
    (a : I → A) (u : I → BVSet.{u, v} A) :
    paperMix a u = ⟨Σ i : I, (u i).dom, fun p ↦ (u p.1).elem p.2,
      fun p ↦ ⨆ k : I, a k ⊓ BVSet.hvMem ((u p.1).elem p.2) (u k)⟩ := rfl
@[simp, grind =] theorem dom_paperMix {A : Type v} [Order.Frame A] {I : Type u}
    (a : I → A) (u : I → BVSet.{u, v} A) : (paperMix a u).dom = Σ i : I, (u i).dom := rfl
@[simp, grind =] theorem elem_paperMix {A : Type v} [Order.Frame A] {I : Type u}
    (a : I → A) (u : I → BVSet.{u, v} A) (p : Σ i : I, (u i).dom) :
    (paperMix a u).elem p = (u p.1).elem p.2 := rfl
@[simp, grind =] theorem val_paperMix {A : Type v} [Order.Frame A] {I : Type u}
    (a : I → A) (u : I → BVSet.{u, v} A) (p : Σ i : I, (u i).dom) :
    (paperMix a u).val p = ⨆ k : I, a k ⊓ BVSet.hvMem ((u p.1).elem p.2) (u k) := rfl

/-- **Compatibility Mixing Lemma**: if `a i ⊓ a j ≤ hvEq (u i) (u j)` for all `i, j : I`, then
`a i ≤ hvEq (u i) (paperMix a u)` for every `i : I`. -/
theorem le_hvEq_paperMix {A : Type v} [Order.Frame A] {I : Type u}
    {a : I → A} {u : I → BVSet.{u, v} A}
    (hcompat : ∀ i j : I, a i ⊓ a j ≤ BVSet.hvEq (u i) (u j)) (i : I) :
    a i ≤ BVSet.hvEq (u i) (paperMix a u) := by
  rw [BVSet.hvEq_eq_inf]
  refine le_inf (le_iInf fun j ↦ le_himp_iff.mpr ?_)
    (le_iInf fun (p : Σ i₀ : I, (u i₀).dom) ↦ le_himp_iff.mpr ?_)
  · exact ((inf_le_inf_left (a i) (BVSet.val_le_hvMem_elem (u i) j)).trans
      (le_iSup (fun k : I ↦ a k ⊓ BVSet.hvMem ((u i).elem j) (u k)) i)).trans
      (BVSet.val_le_hvMem_elem (paperMix a u) ⟨i, j⟩)
  · rw [val_paperMix, elem_paperMix, inf_iSup_eq]
    refine iSup_le fun k ↦ ?_
    rw [← inf_assoc]
    have hik : a i ⊓ a k ≤ BVSet.hvEq (u k) (u i) := by rw [BVSet.hvEq_symm]; exact hcompat i k
    exact (inf_le_inf_right _ hik).trans (BVSet.hvMem_congr_right ((u p.1).elem p.2) (u k) (u i))

/-- Sentence-valuation form of the Compatibility Mixing Lemma for any Fidel set valuation `v`. -/
theorem le_eval_eq_paperMix {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {I : Type u} {a : I → A} {u : I → BVSet.{u, v} A}
    (hcompat : ∀ i j : I, a i ⊓ a j ≤ BVSet.hvEq (u i) (u j)) (i : I) :
    a i ≤ v (.eq (.param (u i)) (.param (paperMix a u))) := by
  rw [v.map_eq, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param]
  exact le_hvEq_paperMix hcompat i

/-- Pairwise disjointness of `a : I → A` implies `a i ⊓ a j ≤ hvEq (u i) (u j)`. -/
theorem compat_of_pairwise_disjoint {A : Type v} [Order.Frame A] {I : Type u}
    {a : I → A} (ha : Pairwise (Function.onFun Disjoint a)) (u : I → BVSet.{u, v} A)
    (i j : I) : a i ⊓ a j ≤ BVSet.hvEq (u i) (u j) := by
  by_cases hij : i = j
  · subst hij; rw [BVSet.hvEq_refl]; exact le_top
  · rw [disjoint_iff.mp (ha hij)]; exact bot_le

/-- `paperMix a u` and `BVSet.mix a u` have Heyting equality value `⊤` unconditionally. -/
theorem hvEq_paperMix_mix_eq_top {A : Type v} [Order.Frame A] {I : Type u}
    (a : I → A) (u : I → BVSet.{u, v} A) : BVSet.hvEq (paperMix a u) (BVSet.mix a u) = ⊤ := by
  rw [eq_top_iff, BVSet.hvEq_eq_inf]
  refine le_inf (le_iInf fun (p : Σ i₀ : I, (u i₀).dom) ↦ ?_)
    (le_iInf fun (p : Σ i₀ : I, (u i₀).dom) ↦ ?_)
  · rw [le_himp_iff, top_inf_eq, val_paperMix, elem_paperMix]
    refine iSup_le fun k ↦ ?_
    rw [BVSet.hvMem_eq_iSup ((u p.1).elem p.2) (u k), inf_iSup_eq]
    refine iSup_le fun m ↦ ?_
    rw [← inf_assoc, BVSet.hvMem_eq_iSup]
    exact le_iSup_of_le (⟨k, m⟩ : Σ i : I, (u i).dom) (by rw [BVSet.val_mix, BVSet.elem_mix])
  · rw [le_himp_iff, top_inf_eq, BVSet.val_mix, BVSet.elem_mix]
    exact ((inf_le_inf_left (a p.1) (BVSet.val_le_hvMem_elem (u p.1) p.2)).trans
      (le_iSup (fun k : I ↦ a k ⊓ BVSet.hvMem ((u p.1).elem p.2) (u k)) p.1)).trans
      (BVSet.val_le_hvMem_elem (paperMix a u) p)

/-! ### Antichain Refinability, `LambdaFrame` Counterexample, and Repaired Witness Theorem -/

/-- Antichain refinability of `H`: every `S ⊆ H` admits an antichain `B` refining `S` with
`sSup S = sSup B`. -/
def IsAntichainRefinable (H : Type*) [Order.Frame H] : Prop :=
  ∀ S : Set H, ∃ B : Set H, (∀ b ∈ B, ∃ a ∈ S, b ≤ a) ∧ IsAntichain (· ≤ ·) B ∧ sSup S = sSup B

theorem isAntichainRefinable_def (H : Type*) [Order.Frame H] :
    IsAntichainRefinable H = ∀ S : Set H, ∃ B : Set H,
      (∀ b ∈ B, ∃ a ∈ S, b ≤ a) ∧ IsAntichain (· ≤ ·) B ∧ sSup S = sSup B := by rfl

@[grind =] theorem isAntichainRefinable_iff {H : Type*} [Order.Frame H] :
    IsAntichainRefinable H ↔ ∀ S : Set H, ∃ B : Set H,
      (∀ b ∈ B, ∃ a ∈ S, b ≤ a) ∧ IsAntichain (· ≤ ·) B ∧ sSup S = sSup B := by rfl

/-- `Order.Frame.IsRefinable` implies `IsAntichainRefinable` by discarding `⊥`. -/
theorem isAntichainRefinable_of_isRefinable {H : Type*} [Order.Frame H]
    (hRef : Order.Frame.IsRefinable H) : IsAntichainRefinable H := by
  intro S; obtain ⟨T, hTref, hTdisj, hTsup⟩ := Order.Frame.isRefinable_iff.mp hRef S
  refine ⟨T \ {⊥}, fun b hb ↦ hTref b hb.1, fun x hx y hy hne hxy ↦ ?_, ?_⟩
  · exact hx.2 (Set.mem_singleton_iff.mpr (le_bot_iff.mp (hTdisj hx.1 hy.1 hne le_rfl hxy)))
  · rw [sSup_sdiff_singleton_bot, hTsup]

/-- Every finite frame satisfies `IsAntichainRefinable` via maximal elements of `S`. -/
theorem isAntichainRefinable_of_finite (H : Type*) [Order.Frame H] [Finite H] :
    IsAntichainRefinable H := by
  classical
  cases nonempty_fintype H; intro S
  let B : Set H := {b ∈ S | ∀ a ∈ S, b ≤ a → a = b}
  have hex_max : ∀ x ∈ S, ∃ b ∈ B, x ≤ b := fun x hx ↦ by
    have hwf : WellFounded (fun a b : H ↦ b < a) := Finite.wellFounded_of_trans_of_irrefl _
    induction x using hwf.induction with
    | h x ih =>
      by_cases hmax : ∀ a ∈ S, x ≤ a → a = x
      · exact ⟨x, ⟨hx, hmax⟩, le_rfl⟩
      · push Not at hmax; obtain ⟨a, haS, hxa, hne⟩ := hmax
        obtain ⟨b, hbB, hab⟩ := ih a (lt_of_le_of_ne hxa hne.symm) haS
        exact ⟨b, hbB, hxa.trans hab⟩
  refine ⟨B, fun b hb ↦ ⟨b, hb.1, le_rfl⟩, fun x hx y hy hne hxy ↦ hne (hx.2 y hy.1 hxy).symm, ?_⟩
  refine le_antisymm (sSup_le fun x hx ↦ ?_) (sSup_le_sSup fun b hb ↦ hb.1)
  obtain ⟨b, hbB, hxb⟩ := hex_max x hx; exact hxb.trans (le_sSup hbB)

/-- Five-element open-set frame `bot < mid < left, right < top` with `left ⊔ right = top` and
`left ⊓ right = mid ≠ bot`. -/
inductive LambdaFrame : Type where
  | /-- Least element `⊥`. -/ bot
  | /-- Nonzero meet `left ⊓ right`. -/ mid
  | /-- Left branch below `⊤`. -/ left
  | /-- Right branch below `⊤`. -/ right
  | /-- Greatest element `⊤ = left ⊔ right`. -/ top
  deriving DecidableEq

/-- Boolean decision procedure for the partial order on `LambdaFrame`. -/
@[expose] def LambdaFrame.leBool : LambdaFrame → LambdaFrame → Bool
  | .bot, _ => true | .mid, .bot => false | .mid, _ => true
  | .left, .left | .left, .top => true | .left, _ => false
  | .right, .right | .right, .top => true | .right, _ => false
  | .top, .top => true | .top, _ => false
/-- Binary join on `LambdaFrame`. -/
@[expose] def LambdaFrame.sup : LambdaFrame → LambdaFrame → LambdaFrame
  | .bot, y => y | x, .bot => x | .top, _ | _, .top => .top
  | .mid, y => y | x, .mid => x | .left, .left => .left | .right, .right => .right
  | .left, .right | .right, .left => .top
/-- Binary meet on `LambdaFrame`. -/
@[expose] def LambdaFrame.inf : LambdaFrame → LambdaFrame → LambdaFrame
  | .bot, _ | _, .bot => .bot | .top, y => y | x, .top => x
  | .left, .left => .left | .right, .right => .right | _, _ => .mid
/-- Heyting implication on `LambdaFrame`. -/
@[expose] def LambdaFrame.himp (x y : LambdaFrame) : LambdaFrame :=
  if x.leBool y then .top
  else match x, y with
    | .top, y => y | .left, .mid | .left, .right => .right
    | .right, .mid | .right, .left => .left | _, _ => .bot

instance instFintypeLambdaFrame : Fintype LambdaFrame :=
  ⟨{.bot, .mid, .left, .right, .top}, fun x ↦ by cases x <;> decide⟩
instance instNontrivialLambdaFrame : Nontrivial LambdaFrame := ⟨⟨.bot, .top, by decide⟩⟩

instance instPartialOrderLambdaFrame : PartialOrder LambdaFrame where
  le x y := x.leBool y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

instance instDecidableLELambdaFrame : DecidableRel ((· ≤ ·) : LambdaFrame → LambdaFrame → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

instance instHeytingAlgebraLambdaFrame : HeytingAlgebra LambdaFrame where
  sup := LambdaFrame.sup; inf := LambdaFrame.inf; top := .top; bot := .bot
  compl x := x.himp .bot; himp := LambdaFrame.himp; himp_bot _ := rfl
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide

noncomputable instance instFrameLambdaFrame : Order.Frame LambdaFrame where
  __ := instHeytingAlgebraLambdaFrame
  sSup s := (@Finset.filter LambdaFrame (· ∈ s) (Classical.decPred _) Finset.univ).sup id
  sInf s := (@Finset.filter LambdaFrame (· ∈ s) (Classical.decPred _) Finset.univ).inf id
  isLUB_sSup s := by
    classical exact ⟨fun a ha ↦ Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
      fun _ ha ↦ Finset.sup_le fun _ hb ↦ ha (Finset.mem_filter.mp hb).2⟩
  isGLB_sInf s := by
    classical exact ⟨fun a ha ↦ Finset.inf_le (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
      fun _ ha ↦ Finset.le_inf fun _ hb ↦ ha (Finset.mem_filter.mp hb).2⟩

/-- `LambdaFrame` satisfies `IsAntichainRefinable`. -/
theorem isAntichainRefinable_lambdaFrame : IsAntichainRefinable LambdaFrame :=
  isAntichainRefinable_of_finite LambdaFrame

private lemma lambda_eq_right_of_le_or {x : LambdaFrame} (hor : x ≤ .left ∨ x ≤ .right)
    (hnl : ¬ x ≤ .left) : x = .right := by cases x <;> revert hor hnl <;> decide
private lemma lambda_eq_left_of_le_or {x : LambdaFrame} (hor : x ≤ .left ∨ x ≤ .right)
    (hnr : ¬ x ≤ .right) : x = .left := by cases x <;> revert hor hnr <;> decide

/-- `LambdaFrame` fails `Order.Frame.IsRefinable` on `{.left, .right}`. -/
theorem not_isRefinable_lambdaFrame : ¬ Order.Frame.IsRefinable LambdaFrame := by
  intro hRef
  obtain ⟨T, hTref, hTdisj, hTsup⟩ :=
    Order.Frame.isRefinable_iff.mp hRef ({.left, .right} : Set LambdaFrame)
  have hsup_lr : sSup ({.left, .right} : Set LambdaFrame) = ⊤ := top_unique <|
    (show LambdaFrame.left ⊔ LambdaFrame.right = ⊤ by decide) ▸
      sup_le (le_sSup (by simp)) (le_sSup (by simp))
  rw [hsup_lr] at hTsup
  have hex_nl : ∃ b ∈ T, ¬ b ≤ .left := by
    by_contra hall; push Not at hall
    exact absurd (hTsup ▸ sSup_le hall : (⊤ : LambdaFrame) ≤ .left) (by decide)
  have hex_nr : ∃ b ∈ T, ¬ b ≤ .right := by
    by_contra hall; push Not at hall
    exact absurd (hTsup ▸ sSup_le hall : (⊤ : LambdaFrame) ≤ .right) (by decide)
  obtain ⟨b₁, hb₁T, hnl⟩ := hex_nl; obtain ⟨b₂, hb₂T, hnr⟩ := hex_nr
  have hmem_or {b : LambdaFrame} (hb : b ∈ T) : b ≤ .left ∨ b ≤ .right := by
    obtain ⟨a, ha, hba⟩ := hTref b hb
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · exact Or.inl hba
    · rw [Set.mem_singleton_iff.mp ha'] at hba; exact Or.inr hba
  have hb₁ := lambda_eq_right_of_le_or (hmem_or hb₁T) hnl
  have hb₂ := lambda_eq_left_of_le_or (hmem_or hb₂T) hnr
  subst hb₁ hb₂
  exact absurd (disjoint_iff_inf_le.mp (hTdisj hb₁T hb₂T (by decide))) (by decide)

private def lambdaLeftName : BVSet.{0, 0} LambdaFrame :=
  ⟨PUnit, fun _ ↦ BVSet.empty, fun _ ↦ .left⟩
private noncomputable def lambdaRightName : BVSet.{0, 0} LambdaFrame :=
  ⟨PUnit, fun _ ↦ BVSet.singleton BVSet.empty, fun _ ↦ .right⟩

/-- Negation-free 1-variable formula refuting the Witness Theorem on `LambdaFrame`. -/
noncomputable def witnessCounterexampleFormula : SetFormula (BVSet.{0, 0} LambdaFrame) 1 :=
  .or (.and (.eq (.bvar 0) (.param BVSet.empty))
        (.mem (.param BVSet.empty) (.param lambdaLeftName)))
      (.and (.eq (.bvar 0) (.param (BVSet.singleton BVSet.empty)))
        (.mem (.param (BVSet.singleton BVSet.empty)) (.param lambdaRightName)))

/-- Standard Leibniz Fidel set valuation on `FidelStructure.saturated LambdaFrame`. -/
noncomputable def lambdaSaturatedValuation :
    FidelSetValuation.{0, 0} (FidelStructure.saturated LambdaFrame) :=
  FidelSetValuation.standard.{0, 0} (FidelStructure.saturated LambdaFrame)
    FidelStructure.top_mem_saturated_negSet FidelStructure.saturated_negSet_top

theorem lambdaSaturatedValuation_def :
    lambdaSaturatedValuation =
      FidelSetValuation.standard.{0, 0} (FidelStructure.saturated LambdaFrame)
        FidelStructure.top_mem_saturated_negSet FidelStructure.saturated_negSet_top := by rfl

private lemma hvEq_empty_singleton_empty_lambda :
    BVSet.hvEq (BVSet.empty : BVSet.{0, 0} LambdaFrame) (BVSet.singleton BVSet.empty) = ⊥ := by
  rw [BVSet.singleton_def, eq_bot_iff, BVSet.hvEq_eq_inf]
  refine inf_le_right.trans ((iInf_le _ (⟨true⟩ : ULift.{0} Bool)).trans ?_)
  rw [BVSet.val_pair, BVSet.elem_pair, Bool.cond_true, BVSet.hvMem_empty, top_himp]

private lemma hvMem_lambdaLeftName : BVSet.hvMem BVSet.empty lambdaLeftName = .left := by
  rw [lambdaLeftName, BVSet.hvMem_mk, BVSet.hvEq_refl]; simp
private lemma hvMem_lambdaRightName :
    BVSet.hvMem (BVSet.singleton BVSet.empty) lambdaRightName = .right := by
  rw [lambdaRightName, BVSet.hvMem_mk, BVSet.hvEq_refl]; simp

private lemma eval_witness (S : FidelStructure LambdaFrame) (v : FidelSetValuation.{0, 0} S)
    (u : BVSet.{0, 0} LambdaFrame) :
    v (witnessCounterexampleFormula.inst1 u) = (BVSet.hvEq u BVSet.empty ⊓ .left) ⊔
      (BVSet.hvEq u (BVSet.singleton BVSet.empty) ⊓ .right) := by
  rw [witnessCounterexampleFormula, SetFormula.inst1_def, SetFormula.inst_def]
  simp only [SetFormula.subst_or, SetFormula.subst_and, SetFormula.subst_eq, SetFormula.subst_mem,
    SetTerm.subst_bvar, SetTerm.subst_param, Fin.cases_zero, v.map_or, v.map_and, v.map_eq,
    v.map_mem, SetTerm.paramOfZero_param, hvMem_lambdaLeftName, hvMem_lambdaRightName]

private lemma mid_le_inf_of_sup_eq_top {a b : LambdaFrame}
    (h : (a ⊓ .left) ⊔ (b ⊓ .right) = ⊤) : .mid ≤ a ⊓ b := by
  cases a <;> cases b <;> revert h <;> decide

/-- Over `LambdaFrame`, `.ex witnessCounterexampleFormula` holds in `v`, yet no `u` validates
`witnessCounterexampleFormula.inst1 u`. -/
theorem not_exists_models_witness_lambdaFrame (S : FidelStructure LambdaFrame)
    (v : FidelSetValuation.{0, 0} S) :
    v.Models (.ex witnessCounterexampleFormula) ∧
      ¬ ∃ u : BVSet.{0, 0} LambdaFrame, v.Models (witnessCounterexampleFormula.inst1 u) := by
  refine ⟨FidelSetValuation.models_iff.mpr (top_unique ?_), fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [v.map_ex, show (⊤ : LambdaFrame) = .left ⊔ .right by decide]
    have hL : LambdaFrame.left ≤ v (witnessCounterexampleFormula.inst1 BVSet.empty) := by
      rw [eval_witness, BVSet.hvEq_refl, top_inf_eq]; exact le_sup_left
    have hR : LambdaFrame.right ≤
        v (witnessCounterexampleFormula.inst1 (BVSet.singleton BVSet.empty)) := by
      rw [eval_witness, BVSet.hvEq_refl, top_inf_eq]; exact le_sup_right
    exact sup_le (hL.trans (le_iSup (fun x ↦ v (witnessCounterexampleFormula.inst1 x)) _))
      (hR.trans (le_iSup (fun x ↦ v (witnessCounterexampleFormula.inst1 x)) _))
  · rw [FidelSetValuation.models_iff, eval_witness] at hu
    have hmid := mid_le_inf_of_sup_eq_top hu
    rw [BVSet.hvEq_symm u BVSet.empty] at hmid
    have htrans := hmid.trans (BVSet.hvEq_trans BVSet.empty u (BVSet.singleton BVSet.empty))
    rw [hvEq_empty_singleton_empty_lambda] at htrans; exact absurd htrans (by decide)

/-- Counterexample to the literal antichain-refinable Witness Theorem on a Leibniz model. -/
theorem lambdaFrame_witness_erratum :
    IsAntichainRefinable LambdaFrame ∧ lambdaSaturatedValuation.IsLeibniz ∧
      witnessCounterexampleFormula.IsNegFree ∧
      lambdaSaturatedValuation.Models (.ex witnessCounterexampleFormula) ∧
      ¬ ∃ u : BVSet.{0, 0} LambdaFrame,
          lambdaSaturatedValuation.Models (witnessCounterexampleFormula.inst1 u) := by
  have h := not_exists_models_witness_lambdaFrame _ lambdaSaturatedValuation
  refine ⟨isAntichainRefinable_lambdaFrame, ?_, by rw [witnessCounterexampleFormula]; simp,
    h.1, h.2⟩
  rw [lambdaSaturatedValuation_def]; exact standard_isLeibniz _ _ _

/-- **Repaired Witness Theorem**: over any pairwise-disjoint refinable frame `A : Type u` and
Leibniz valuation `v`, `.ex ψ` yields a `paperMix` witness `u` with `v.Models (ψ.inst1 u)`. -/
theorem witness_theorem_of_isRefinable {A : Type u} [Order.Frame A] {S : FidelStructure A}
    (hRef : Order.Frame.IsRefinable A) {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    {ψ : SetFormula (BVSet.{u, u} A) 1} (hex : v.Models (.ex ψ)) :
    ∃ u : BVSet.{u, u} A, v.Models (ψ.inst1 u) := by
  let X : Set A := Set.range (fun x : BVSet.{u, u} A ↦ v (ψ.inst1 x))
  obtain ⟨T, hTref, hTdisj, hTsup⟩ := Order.Frame.isRefinable_iff.mp hRef X
  have hsX : sSup X = ⊤ := by
    rw [sSup_range, ← v.map_ex ψ]; exact FidelSetValuation.models_iff.mp hex
  choose w hw using fun b : T ↦ show ∃ x : BVSet.{u, u} A, b.1 ≤ v (ψ.inst1 x) by
    obtain ⟨_, ⟨x, rfl⟩, hba⟩ := hTref b.1 b.2; exact ⟨x, hba⟩
  have hdisj : Pairwise (Function.onFun Disjoint (Subtype.val : T → A)) :=
    fun b₁ b₂ hne ↦ hTdisj b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)
  let u : BVSet.{u, u} A := paperMix (Subtype.val : T → A) w
  refine ⟨u, FidelSetValuation.models_iff.mpr (top_unique ?_)⟩
  have hT_eq : sSup T = ⨆ b : T, (b : A) :=
    le_antisymm (sSup_le fun b hb ↦ le_iSup (fun x : T ↦ (x : A)) ⟨b, hb⟩)
      (iSup_le fun b ↦ le_sSup b.2)
  rw [← hsX, ← hTsup, hT_eq]
  exact iSup_le fun b ↦ (le_inf (le_hvEq_paperMix (compat_of_pairwise_disjoint hdisj w) b)
    (hw b)).trans (FidelSetValuation.isLeibniz_iff.mp hv ψ (w b) u)

/-- Equivalence form of the Witness Theorem under `IsRefinable A` and `v.IsLeibniz`. -/
theorem models_ex_iff_exists_models_of_isRefinable {A : Type u} [Order.Frame A]
    {S : FidelStructure A} (hRef : Order.Frame.IsRefinable A)
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz) (ψ : SetFormula (BVSet.{u, u} A) 1) :
    v.Models (.ex ψ) ↔ ∃ u : BVSet.{u, u} A, v.Models (ψ.inst1 u) := by
  refine ⟨witness_theorem_of_isRefinable hRef hv, fun ⟨u, hu⟩ ↦ ?_⟩
  rw [FidelSetValuation.models_iff, v.map_ex]
  exact top_unique ((FidelSetValuation.models_iff.mp hu).symm.le.trans
    (le_iSup (fun x ↦ v (ψ.inst1 x)) u))

/-- Witness Theorem specialization to complete Boolean algebras. -/
theorem witness_theorem_of_completeBooleanAlgebra {B : Type u} [CompleteBooleanAlgebra B]
    {S : FidelStructure B} {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    {ψ : SetFormula (BVSet.{u, u} B) 1} (hex : v.Models (.ex ψ)) :
    ∃ u : BVSet.{u, u} B, v.Models (ψ.inst1 u) :=
  witness_theorem_of_isRefinable (Order.Frame.isRefinable_of_completeBooleanAlgebra B) hv hex

/-- Witness Theorem specialization to finite complete linear orders (including `Fin 3`). -/
theorem witness_theorem_of_finite_linearOrder {A : Type u} [CompleteLinearOrder A] [Finite A]
    {S : FidelStructure A} {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    {ψ : SetFormula (BVSet.{u, u} A) 1} (hex : v.Models (.ex ψ)) :
    ∃ u : BVSet.{u, u} A, v.Models (ψ.inst1 u) :=
  witness_theorem_of_isRefinable (Order.Frame.isRefinable_of_finite_linearOrder A) hv hex

/-! ### Complete $C_\omega$-Substructures and Restricted Negation-Free Absoluteness -/

/-- `S'` is a **complete $C_\omega$-substructure** of `S` along `f : CompleteHeytingHom A' A` if
`f` is injective and `f '' S'.negSet x ⊆ S.negSet (f x)` for all `x : A'`. -/
def IsCompleteSubstructure {A' : Type w} {A : Type v} [Order.Frame A'] [Order.Frame A]
    (S' : FidelStructure A') (S : FidelStructure A) (f : CompleteHeytingHom A' A) : Prop :=
  Function.Injective f ∧ ∀ x : A', f '' S'.negSet x ⊆ S.negSet (f x)

theorem isCompleteSubstructure_def {A' : Type w} {A : Type v} [Order.Frame A'] [Order.Frame A]
    (S' : FidelStructure A') (S : FidelStructure A) (f : CompleteHeytingHom A' A) :
    IsCompleteSubstructure S' S f =
      (Function.Injective f ∧ ∀ x : A', f '' S'.negSet x ⊆ S.negSet (f x)) := by rfl

@[simp, grind =] theorem isCompleteSubstructure_iff {A' : Type w} {A : Type v}
    [Order.Frame A'] [Order.Frame A] {S' : FidelStructure A'} {S : FidelStructure A}
    {f : CompleteHeytingHom A' A} :
    IsCompleteSubstructure S' S f ↔
      Function.Injective f ∧ ∀ x : A', f '' S'.negSet x ⊆ S.negSet (f x) := by rfl

/-- An injective `f : CompleteHeytingHom A' A` induces an injective embedding `BVSet.hvMap f`. -/
theorem hvMap_injective {A' : Type w} {A : Type v} [Order.Frame A'] [Order.Frame A]
    {f : CompleteHeytingHom A' A} (hf : Function.Injective f) :
    Function.Injective (BVSet.hvMap f : BVSet.{u, w} A' → BVSet.{u, v} A) := by
  intro x; induction x with
  | mk α g r ih =>
    intro y hxy; cases y with
    | mk β g' r' =>
      rw [BVSet.hvMap_mk, BVSet.hvMap_mk] at hxy
      rcases BVSet.mk.inj hxy with ⟨rfl, hg, hr⟩
      have hg' : (fun i ↦ BVSet.hvMap f (g i)) = fun i ↦ BVSet.hvMap f (g' i) := eq_of_heq hg
      have hr' : (fun i ↦ f (r i)) = fun i ↦ f (r' i) := eq_of_heq hr
      congr <;> funext i
      · exact ih i (congr_fun hg' i)
      · exact hf (congr_fun hr' i)

/-- Along any complete $C_\omega$-substructure, `f` maps negation values into `S.negSet`. -/
theorem IsCompleteSubstructure.map_neg_mem {A' : Type w} {A : Type v}
    [Order.Frame A'] [Order.Frame A] {S' : FidelStructure A'} {S : FidelStructure A}
    {f : CompleteHeytingHom A' A} (hsub : IsCompleteSubstructure S' S f)
    (v' : FidelSetValuation.{u, w} S') (φ : SetFormula (BVSet.{u, w} A') 0) :
    f (v' (.neg φ)) ∈ S.negSet (f (v' φ)) :=
  hsub.2 (v' φ) ⟨v' (.neg φ), v'.map_neg_mem φ, rfl⟩

private lemma term_eval_map {P : Type*} {Q : Type*} {n : ℕ} (g : P → Q) (ρ : Fin n → P) :
    ∀ t : SetTerm P n, (t.map g).eval (g ∘ ρ) id = g (t.eval ρ id)
  | .bvar _ => rfl
  | .param _ => rfl

private lemma fin_cases_comp {α β : Type*} {n : ℕ} (g : α → β) (x : α) (ρ : Fin n → α) :
    Fin.cases (g x) (g ∘ ρ) = g ∘ Fin.cases x ρ := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- **Subframe / Complete Heyting Homomorphism Absoluteness**: every complete Heyting homomorphism
`f : CompleteHeytingHom A' A` commutes with the evaluation of restricted negation-free formulas
along `hvMap f`. -/
theorem eval_map_hvMap_of_isRestricted {A' : Type w} {A : Type v}
    [Order.Frame A'] [Order.Frame A] {S' : FidelStructure A'} {S : FidelStructure A}
    (f : CompleteHeytingHom A' A) (v' : FidelSetValuation.{u, w} S')
    (v : FidelSetValuation.{u, v} S) {n : ℕ} {φ : SetFormula (BVSet.{u, w} A') n}
    (hres : φ.IsRestricted) (hnf : φ.IsNegFree) (ρ : Fin n → BVSet.{u, w} A') :
    v ((φ.map (hvMap f)).close (hvMap f ∘ ρ)) = f (v' (φ.close ρ)) := by
  induction hres with
  | eq t₁ t₂ =>
    simp only [SetFormula.map_eq, close_eq, FidelSetValuation.map_eq, SetTerm.paramOfZero_param,
      term_eval_map, hvEq_hvMap]
  | mem t₁ t₂ =>
    simp only [SetFormula.map_mem, close_mem, FidelSetValuation.map_mem, SetTerm.paramOfZero_param,
      term_eval_map, hvMem_hvMap]
  | and _ _ ih₁ ih₂ =>
    simp only [SetFormula.map_and, close_and, FidelSetValuation.map_and, ih₁ hnf.1 ρ,
      ih₂ hnf.2 ρ, map_inf]
  | or _ _ ih₁ ih₂ =>
    simp only [SetFormula.map_or, close_or, FidelSetValuation.map_or, ih₁ hnf.1 ρ,
      ih₂ hnf.2 ρ, map_sup]
  | imp _ _ ih₁ ih₂ =>
    simp only [SetFormula.map_imp, close_imp, FidelSetValuation.map_imp, ih₁ hnf.1 ρ,
      ih₂ hnf.2 ρ, map_himp]
  | neg _ _ => exact False.elim hnf
  | @bex n' t ψ _ ih =>
    simp only [isNegFree_bex] at hnf
    rw [map_bex, eval_close_bex_of_isNegFree v _ _ ((isNegFree_map _).2 hnf),
      eval_close_bex_of_isNegFree v' _ _ hnf, term_eval_map]
    rcases heval : t.eval ρ id with ⟨α, g, r⟩
    change (⨆ i : α, f (r i) ⊓
        v ((ψ.map (hvMap f)).close (Fin.cases (hvMap f (g i)) (hvMap f ∘ ρ)))) =
      f (⨆ i : α, r i ⊓ v' (ψ.close (Fin.cases (g i) ρ)))
    rw [map_iSup]
    refine iSup_congr fun i ↦ ?_
    rw [map_inf, fin_cases_comp, ih hnf (Fin.cases (g i) ρ)]
  | @ball n' t ψ _ ih =>
    simp only [isNegFree_ball] at hnf
    rw [map_ball, eval_close_ball_of_isNegFree v _ _ ((isNegFree_map _).2 hnf),
      eval_close_ball_of_isNegFree v' _ _ hnf, term_eval_map]
    rcases heval : t.eval ρ id with ⟨α, g, r⟩
    change (⨅ i : α, f (r i) ⇨
        v ((ψ.map (hvMap f)).close (Fin.cases (hvMap f (g i)) (hvMap f ∘ ρ)))) =
      f (⨅ i : α, r i ⇨ v' (ψ.close (Fin.cases (g i) ρ)))
    rw [map_iInf]
    refine iInf_congr fun i ↦ ?_
    rw [map_himp, fin_cases_comp, ih hnf (Fin.cases (g i) ρ)]

/-- Closed-sentence form of `eval_map_hvMap_of_isRestricted`. -/
theorem eval_map_hvMap_of_isRestricted_zero {A' : Type w} {A : Type v}
    [Order.Frame A'] [Order.Frame A] {S' : FidelStructure A'} {S : FidelStructure A}
    (f : CompleteHeytingHom A' A) (v' : FidelSetValuation.{u, w} S')
    (v : FidelSetValuation.{u, v} S) {φ : SetFormula (BVSet.{u, w} A') 0}
    (hres : φ.IsRestricted) (hnf : φ.IsNegFree) :
    v (φ.map (hvMap f)) = f (v' φ) := by
  have h := eval_map_hvMap_of_isRestricted f v' v hres hnf Fin.elim0
  simpa only [close_zero] using h

/-- **Restricted Negation-Free Substructure Commutation** along `BVSet.hvMap f`. -/
theorem eval_restricted_negFree_hvMap {A' : Type w} {A : Type v}
    [Order.Frame A'] [Order.Frame A] {S' : FidelStructure A'} {S : FidelStructure A}
    (f : CompleteHeytingHom A' A) (v' : FidelSetValuation.{u, w} S')
    (v : FidelSetValuation.{u, v} S) {n : ℕ} {ψ : SetFormula (BVSet.{u, w} A') n}
    (hres : ψ.IsRestricted) (hnf : ψ.IsNegFree) (ρ : Fin n → BVSet.{u, w} A') :
    v ((ψ.map (BVSet.hvMap f)).close (BVSet.hvMap f ∘ ρ)) = f (v' (ψ.close ρ)) :=
  eval_map_hvMap_of_isRestricted f v' v hres hnf ρ

/-- **Restricted Negation-Free Substructure Absoluteness** along `IsCompleteSubstructure`. -/
theorem IsCompleteSubstructure.models_restricted_negFree_iff {A' : Type w} {A : Type v}
    [Order.Frame A'] [Order.Frame A] {S' : FidelStructure A'} {S : FidelStructure A}
    {f : CompleteHeytingHom A' A} (hsub : IsCompleteSubstructure S' S f)
    (v' : FidelSetValuation.{u, w} S') (v : FidelSetValuation.{u, v} S)
    {n : ℕ} {ψ : SetFormula (BVSet.{u, w} A') n} (hres : ψ.IsRestricted) (hnf : ψ.IsNegFree)
    (ρ : Fin n → BVSet.{u, w} A') :
    v.Models ((ψ.map (BVSet.hvMap f)).close (BVSet.hvMap f ∘ ρ)) ↔ v'.Models (ψ.close ρ) := by
  rw [FidelSetValuation.models_iff, FidelSetValuation.models_iff,
    eval_restricted_negFree_hvMap f v' v hres hnf ρ, ← map_top f, hsub.1.eq_iff]

/-! ### Two-Valued Substructure $\langle \mathbf{2}, N_{\mathbf{2}} \rangle$ and Check Names -/

/-- `FidelStructure.boolean Bool` is a complete $C_\omega$-substructure over `[Nontrivial A]`. -/
theorem isCompleteSubstructure_boolean_bool {A : Type v} [Order.Frame A] [Nontrivial A]
    (S : FidelStructure A) :
    IsCompleteSubstructure (FidelStructure.boolean Bool) S (CompleteHeytingHom.bool A) := by
  refine ⟨CompleteHeytingHom.bool_injective A, fun b y hy ↦ ?_⟩
  rcases hy with ⟨c, hc, rfl⟩; rw [FidelStructure.mem_boolean_negSet_iff] at hc; subst hc
  cases b <;> simp [CompleteHeytingHom.bool_apply]

/-- Ground check names in `BVSet.{u, v} A` factor through `BVSet.{u, 0} Bool` via `hvMap`. -/
theorem checkZF_eq_hvMap_bool {A : Type v} [Order.Frame A] (s : ZFSet.{u}) :
    BVSet.checkZF (B := A) s =
      BVSet.hvMap (CompleteHeytingHom.bool A) (BVSet.checkZF (B := Bool) s) :=
  (BVSet.hvMap_bool_checkZF (A := A) s).symm

private lemma bool_sup_eq_top_iff {a b : Bool} : a ⊔ b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  cases a <;> cases b <;> decide

private lemma bool_himp_eq_top_iff {a b : Bool} : a ⇨ b = ⊤ ↔ (a = ⊤ → b = ⊤) := by
  cases a <;> cases b <;> decide

private lemma bool_iSup_eq_top_iff {ι : Sort*} {f : ι → Bool} :
    (⨆ i, f i) = ⊤ ↔ ∃ i, f i = ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ top_unique (hi ▸ le_iSup f i)⟩
  by_contra hall
  push Not at hall
  have hbot : (⨆ i, f i) = ⊥ := le_bot_iff.mp <| iSup_le fun i ↦ by
    cases hfi : f i
    · exact le_rfl
    · exact absurd hfi (hall i)
  rw [hbot] at h
  exact Bool.false_ne_true h

/-- **Two-Valued Ground Absoluteness**: in `BVSet.{u, 0} Bool`, every negation-free formula
(including unrestricted quantifiers) is satisfied on check names if and only if it holds classically
in `ZFSet.{u}`. -/
theorem models_bool_iff_holdsZF_of_isNegFree {P : Type*} {S₂ : FidelStructure Bool}
    (v₂ : FidelSetValuation.{u, 0} S₂) (ι : P → ZFSet.{u}) :
    ∀ {n : ℕ} {φ : SetFormula P n}, φ.IsNegFree → ∀ (ρ : Fin n → ZFSet.{u}),
      v₂.Models ((φ.map (checkZF (B := Bool) ∘ ι)).close (checkZF (B := Bool) ∘ ρ)) ↔
        HoldsZF ι ρ φ := by
  suffices ∀ (m : ℕ) {n : ℕ} (φ : SetFormula P n), φ.size ≤ m → φ.IsNegFree →
      ∀ (ρ : Fin n → ZFSet.{u}),
        v₂.Models ((φ.map (checkZF (B := Bool) ∘ ι)).close (checkZF (B := Bool) ∘ ρ)) ↔
          HoldsZF ι ρ φ by
    intro n φ hnf ρ
    exact this φ.size φ le_rfl hnf ρ
  intro m
  induction m with
  | zero =>
    intro n φ hm _ _
    exact absurd (hm.trans_lt (size_pos φ) |>.ne) (by omega)
  | succ m ih =>
    intro n φ hm hnf ρ
    have hterm (t : SetTerm P n) :
        (t.map (checkZF (B := Bool) ∘ ι)).eval (checkZF (B := Bool) ∘ ρ) id =
          checkZF (B := Bool) (t.eval ρ ι) := by
      cases t <;> rfl
    cases φ with
    | eq t₁ t₂ =>
      simp only [FidelSetValuation.models_iff, SetFormula.map_eq, close_eq,
        FidelSetValuation.map_eq, SetTerm.paramOfZero_param, hterm, hvEq_checkZF_eq_top_iff,
        holdsZF_eq]
    | mem t₁ t₂ =>
      simp only [FidelSetValuation.models_iff, SetFormula.map_mem, close_mem,
        FidelSetValuation.map_mem, SetTerm.paramOfZero_param, hterm, hvMem_checkZF_eq_top_iff,
        holdsZF_mem]
    | and ψ₁ ψ₂ =>
      change ψ₁.size + ψ₂.size + 1 ≤ m + 1 at hm
      rw [SetFormula.map_and, close_and, FidelSetValuation.models_iff, FidelSetValuation.map_and,
        inf_eq_top_iff, ← FidelSetValuation.models_iff, ← FidelSetValuation.models_iff,
        ih ψ₁ (by omega) hnf.1 ρ, ih ψ₂ (by omega) hnf.2 ρ, holdsZF_and]
    | or ψ₁ ψ₂ =>
      change ψ₁.size + ψ₂.size + 1 ≤ m + 1 at hm
      rw [SetFormula.map_or, close_or, FidelSetValuation.models_iff, FidelSetValuation.map_or,
        bool_sup_eq_top_iff, ← FidelSetValuation.models_iff, ← FidelSetValuation.models_iff,
        ih ψ₁ (by omega) hnf.1 ρ, ih ψ₂ (by omega) hnf.2 ρ, holdsZF_or]
    | imp ψ₁ ψ₂ =>
      change ψ₁.size + ψ₂.size + 1 ≤ m + 1 at hm
      rw [SetFormula.map_imp, close_imp, FidelSetValuation.models_iff, FidelSetValuation.map_imp,
        bool_himp_eq_top_iff, ← FidelSetValuation.models_iff, ← FidelSetValuation.models_iff,
        ih ψ₁ (by omega) hnf.1 ρ, ih ψ₂ (by omega) hnf.2 ρ, holdsZF_imp]
    | neg _ => exact False.elim hnf
    | ex ψ =>
      change ψ.size + 1 ≤ m + 1 at hm
      simp only [FidelSetValuation.models_iff, SetFormula.map_ex, FidelSetValuation.eval_close_ex,
        bool_iSup_eq_top_iff, holdsZF_ex]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨checkZF s, ?_⟩⟩
      · obtain ⟨s, hs_eq, -⟩ := exists_unique_checkZF_of_bool x
        refine ⟨s, (ih ψ (by omega) hnf (Fin.cases s ρ)).1 ?_⟩
        rw [FidelSetValuation.models_iff, ← fin_cases_comp]
        let θ : SetFormula (BVSet.{u, 0} Bool) 1 :=
          (ψ.map (checkZF (B := Bool) ∘ ι)).subst
            (SetTerm.liftSubst (fun i ↦ .param ((checkZF (B := Bool) ∘ ρ) i)))
        have hθ : θ.IsNegFree := (isNegFree_subst _).2 ((isNegFree_map _).2 hnf)
        have hle := leibniz_of_isNegFree v₂ hθ x (checkZF s)
        rw [inst1_subst_liftSubst, inst1_subst_liftSubst] at hle
        have htop : hvEq x (checkZF (B := Bool) s) = ⊤ := hs_eq
        rw [htop, top_inf_eq, hx] at hle
        exact top_unique hle
      · rw [fin_cases_comp, ← FidelSetValuation.models_iff]
        exact (ih ψ (by omega) hnf (Fin.cases s ρ)).2 hs
    | all ψ =>
      change ψ.size + 1 ≤ m + 1 at hm
      simp only [FidelSetValuation.models_iff, SetFormula.map_all, FidelSetValuation.eval_close_all,
        iInf_eq_top, holdsZF_all]
      refine ⟨fun hall s ↦ ?_, fun hall x ↦ ?_⟩
      · refine (ih ψ (by omega) hnf (Fin.cases s ρ)).1 ?_
        rw [FidelSetValuation.models_iff, ← fin_cases_comp]
        exact hall (checkZF s)
      · obtain ⟨s, hs_eq, -⟩ := exists_unique_checkZF_of_bool x
        have hs : v₂ ((ψ.map (checkZF (B := Bool) ∘ ι)).close
            (Fin.cases (checkZF s) (checkZF (B := Bool) ∘ ρ))) = ⊤ := by
          rw [fin_cases_comp, ← FidelSetValuation.models_iff]
          exact (ih ψ (by omega) hnf (Fin.cases s ρ)).2 (hall s)
        let θ : SetFormula (BVSet.{u, 0} Bool) 1 :=
          (ψ.map (checkZF (B := Bool) ∘ ι)).subst
            (SetTerm.liftSubst (fun i ↦ .param (checkZF (ρ i))))
        have hθ : θ.IsNegFree := (isNegFree_subst _).2 ((isNegFree_map _).2 hnf)
        have hle := leibniz_of_isNegFree v₂ hθ (checkZF s) x
        rw [inst1_subst_liftSubst, inst1_subst_liftSubst] at hle
        have hsym : hvEq (checkZF (B := Bool) s) x = ⊤ := by
          rw [hvEq_symm]
          exact hs_eq
        rw [hsym, top_inf_eq] at hle
        change v₂ ((ψ.map (checkZF (B := Bool) ∘ ι)).close
            (Fin.cases (checkZF s) (checkZF (B := Bool) ∘ ρ))) ≤ _ at hle
        rw [hs] at hle
        exact top_unique hle

/-- **Ground Check Absoluteness** in any nontrivial frame `A`: for every restricted negation-free
formula `φ`, `φ` holds classically in `ZFSet.{u}` under `(ι, ρ)` if and only if its `checkZF`
translation holds in `v`. -/
theorem models_checkZF_iff_holdsZF_of_isRestricted {P : Type*} {A : Type v}
    [Order.Frame A] [Nontrivial A] {S : FidelStructure A} (v : FidelSetValuation.{u, v} S)
    (ι : P → ZFSet.{u}) {n : ℕ} {φ : SetFormula P n} (hres : φ.IsRestricted) (hnf : φ.IsNegFree)
    (ρ : Fin n → ZFSet.{u}) :
    v.Models ((φ.map (checkZF (B := A) ∘ ι)).close (checkZF (B := A) ∘ ρ)) ↔ HoldsZF ι ρ φ := by
  let v₂ : FidelSetValuation.{u, 0} (FidelStructure.boolean Bool) :=
    FidelSetValuation.boolean.{u, 0} Bool
  have hmap_param :
      (checkZF (B := A) ∘ ι) = hvMap (CompleteHeytingHom.bool A) ∘ (checkZF (B := Bool) ∘ ι) := by
    funext p
    exact (hvMap_bool_checkZF (A := A) (ι p)).symm
  have hmap_env :
      (checkZF (B := A) ∘ ρ) = hvMap (CompleteHeytingHom.bool A) ∘ (checkZF (B := Bool) ∘ ρ) := by
    funext i
    exact (hvMap_bool_checkZF (A := A) (ρ i)).symm
  rw [FidelSetValuation.models_iff, hmap_param, ← map_comp, hmap_env,
    eval_map_hvMap_of_isRestricted (CompleteHeytingHom.bool A) v₂ v
      (hres.map _) ((isNegFree_map _).2 hnf) (checkZF (B := Bool) ∘ ρ),
    ← map_top (CompleteHeytingHom.bool A),
    (CompleteHeytingHom.bool_injective A).eq_iff, ← FidelSetValuation.models_iff]
  exact models_bool_iff_holdsZF_of_isNegFree v₂ ι hnf ρ

/-- Closed-sentence form of `models_checkZF_iff_holdsZF_of_isRestricted`: in any nontrivial frame,
a restricted negation-free sentence over `ZFSet` parameters holds in `v` via `checkZF` if and only
if it holds classically in `ZFSet`. -/
theorem models_checkZF_iff_holdsZF0_of_isRestricted {P : Type*} {A : Type v}
    [Order.Frame A] [Nontrivial A] {S : FidelStructure A} (v : FidelSetValuation.{u, v} S)
    (ι : P → ZFSet.{u}) {φ : SetFormula P 0} (hres : φ.IsRestricted) (hnf : φ.IsNegFree) :
    v.Models (φ.map (checkZF (B := A) ∘ ι)) ↔ HoldsZF0 ι φ := by
  have h := models_checkZF_iff_holdsZF_of_isRestricted v ι hres hnf Fin.elim0
  simpa only [close_zero, holdsZF0_iff] using h

/-- **Ground Check Lemma (i)**: $||u \in \hat{s}|| = \bigvee_{x \in s} ||u \approx \hat{x}||$. -/
theorem tecnico_i {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) (s : ZFSet.{u}) (u : BVSet.{u, v} A) :
    v (.mem (.param u) (.param (BVSet.checkZF s))) =
      ⨆ x : {x : ZFSet.{u} // x ∈ s}, v (.eq (.param u) (.param (BVSet.checkZF x.1))) := by
  rw [v.map_mem, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param,
    BVSet.hvMem_checkZF_eq_iSup, iSup_subtype']
  exact iSup_congr fun _ ↦ by rw [v.map_eq, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param]

/-- **Ground Check Lemma (ii), membership**: `u ∈ s ↔ v.Models (.mem (checkZF u) (checkZF s))`. -/
theorem tecnico_ii_mem {A : Type v} [Order.Frame A] [Nontrivial A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) (u s : ZFSet.{u}) :
    u ∈ s ↔ v.Models (.mem (.param (BVSet.checkZF u)) (.param (BVSet.checkZF s))) := by
  rw [FidelSetValuation.models_iff, v.map_mem, SetTerm.paramOfZero_param,
    SetTerm.paramOfZero_param, BVSet.hvMem_checkZF_eq_top_iff]

/-- **Ground Check Lemma (ii), equality**: `u = s ↔ v.Models (.eq (checkZF u) (checkZF s))`. -/
theorem tecnico_ii_eq {A : Type v} [Order.Frame A] [Nontrivial A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) (u s : ZFSet.{u}) :
    u = s ↔ v.Models (.eq (.param (BVSet.checkZF u)) (.param (BVSet.checkZF s))) := by
  rw [FidelSetValuation.models_iff, v.map_eq, SetTerm.paramOfZero_param,
    SetTerm.paramOfZero_param, BVSet.hvEq_checkZF_eq_top_iff]

/-- **Ground Check Lemma (iii)**: every `x : BVSet.{u, 0} Bool` equals a unique `checkZF s`. -/
theorem tecnico_iii (v₂ : FidelSetValuation.{u, 0} (FidelStructure.boolean Bool))
    (x : BVSet.{u, 0} Bool) :
    ∃! s : ZFSet.{u}, v₂.Models (.eq (.param x) (.param (BVSet.checkZF s))) := by
  have hcongr : ∀ s : ZFSet.{u}, v₂.Models (.eq (.param x) (.param (BVSet.checkZF s))) ↔
      BVSet.hvEq x (BVSet.checkZF (B := Bool) s) = true := fun s ↦ by
    rw [FidelSetValuation.models_iff, v₂.map_eq, SetTerm.paramOfZero_param,
      SetTerm.paramOfZero_param]; rfl
  simpa only [hcongr] using BVSet.exists_unique_checkZF_of_bool x

/-- **Ground Check Lemma (iv), two-valued negation-free absoluteness**. -/
theorem tecnico_iv_bool {P : Type*}
    (v₂ : FidelSetValuation.{u, 0} (FidelStructure.boolean Bool)) (ι : P → ZFSet.{u})
    {n : ℕ} {ψ : SetFormula P n} (hnf : ψ.IsNegFree) (ρ : Fin n → ZFSet.{u}) :
    SetFormula.HoldsZF ι ρ ψ ↔
      v₂.Models ((ψ.map (BVSet.checkZF (B := Bool) ∘ ι)).close (BVSet.checkZF (B := Bool) ∘ ρ)) :=
  (models_bool_iff_holdsZF_of_isNegFree v₂ ι hnf ρ).symm

/-- **Ground Check Lemma (iv), general restricted negation-free absoluteness**. -/
theorem tecnico_iv_restricted {P : Type*} {A : Type v} [Order.Frame A] [Nontrivial A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S) (ι : P → ZFSet.{u})
    {n : ℕ} {φ : SetFormula P n} (hres : φ.IsRestricted) (hnf : φ.IsNegFree)
    (ρ : Fin n → ZFSet.{u}) :
    SetFormula.HoldsZF ι ρ φ ↔
      v.Models ((φ.map (BVSet.checkZF (B := A) ∘ ι)).close (BVSet.checkZF (B := A) ∘ ρ)) :=
  (models_checkZF_iff_holdsZF_of_isRestricted v ι hres hnf ρ).symm
end Papers.arxiv_2210_08070
end
