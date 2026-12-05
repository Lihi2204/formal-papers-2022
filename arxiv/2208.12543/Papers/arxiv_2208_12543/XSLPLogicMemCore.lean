module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_12543.XSLPLogicDefs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Direction `(2) ⇒ (1)` Core (`ForestFOMC sig → BinCSPTD`)

Defines the computable checkers (`checkValidStruct`, `checkForestShaped`, `checkGuidedValid`),
reverse-Polish bitmask evaluator (`evalToksRev`), domain/constraint predicates (`domMaskOk`,
`pairMaskOk`), and the reduction `forestFOMCToBinCSPTD`, together with their core lemmas.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Part 3: Direction `(2) ⇒ (1)` (`ForestFOMC sig → BinCSPTD`) -/

/-- Decidable check that `A` is a valid `sig`-structure. -/
@[expose] def checkValidStruct (sig : RelSig) (A : FinRelStruct) : Bool :=
  (A.rels.length == sig.length) &&
    (List.range sig.length).all fun r =>
      (A.rels.getD r []).all fun tup =>
        (tup.length == sig.getD r 0) && tup.all fun x => decide (x ∈ A.univ)

theorem checkValidStruct_eq (sig : RelSig) (A : FinRelStruct) :
    checkValidStruct sig A = (
  (A.rels.length == sig.length) &&
    (List.range sig.length).all fun r =>
      (A.rels.getD r []).all fun tup =>
        (tup.length == sig.getD r 0) && tup.all fun x => decide (x ∈ A.univ)
    ) := rfl

theorem checkValidStruct_eq_true_iff (sig : RelSig) (A : FinRelStruct) :
    checkValidStruct sig A = true ↔ A.IsValidFor sig := by
  unfold checkValidStruct; simp only [FinRelStruct.IsValidFor_unfold_eq]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]

/-- Parent of `u` in `A` via relation `0` (returns `u` if none exists). -/
@[expose] def parentInStruct (A : FinRelStruct) (u : ℕ) : ℕ :=
  match A.univ.find? fun p => decide ([p, u] ∈ A.rels.getD 0 []) with
  | some p => p
  | none => u

theorem parentInStruct_eq (A : FinRelStruct) (u : ℕ) :
    parentInStruct A u = (
  match A.univ.find? fun p => decide ([p, u] ∈ A.rels.getD 0 []) with
  | some p => p
  | none => u
    ) := rfl

/-- Depth of `u` in forest-shaped `A` (number of parent steps to reach a root, or `|A.univ|`). -/
@[expose] def depthInStruct (A : FinRelStruct) (u : ℕ) : ℕ :=
  match (List.range A.univ.length).find? fun m =>
      decide ([(parentInStruct A)^[m] u] ∈ A.rels.getD 1 []) with
  | some m => m
  | none => A.univ.length

theorem depthInStruct_eq (A : FinRelStruct) (u : ℕ) :
    depthInStruct A u = (
  match (List.range A.univ.length).find? fun m =>
      decide ([(parentInStruct A)^[m] u] ∈ A.rels.getD 1 []) with
  | some m => m
  | none => A.univ.length
    ) := rfl

/-- Decidable check for `A.IsForestShaped sig`. -/
@[expose] def checkForestShaped (sig : RelSig) (A : FinRelStruct) : Bool :=
  checkValidStruct sig A &&
    A.univ.all fun u =>
      let isRt := decide ([u] ∈ A.rels.getD 1 [])
      let pars := A.univ.filter fun p => decide ([p, u] ∈ A.rels.getD 0 [])
      (if isRt then pars.isEmpty
       else !pars.isEmpty && pars.all fun p' => p' == pars.getD 0 0) &&
      (List.range A.univ.length).any fun m =>
        decide ([(parentInStruct A)^[m] u] ∈ A.rels.getD 1 [])

theorem checkForestShaped_eq (sig : RelSig) (A : FinRelStruct) :
    checkForestShaped sig A = (
  checkValidStruct sig A &&
    A.univ.all fun u =>
      let isRt := decide ([u] ∈ A.rels.getD 1 [])
      let pars := A.univ.filter fun p => decide ([p, u] ∈ A.rels.getD 0 [])
      (if isRt then pars.isEmpty
       else !pars.isEmpty && pars.all fun p' => p' == pars.getD 0 0) &&
      (List.range A.univ.length).any fun m =>
        decide ([(parentInStruct A)^[m] u] ∈ A.rels.getD 1 [])
    ) := rfl

instance instDecidableFinRelStructHolds (A : FinRelStruct) (r : ℕ) (tup : List ℕ) :
    Decidable (A.holds r tup) :=
  inferInstanceAs (Decidable (tup ∈ A.rels.getD r []))

/-- Structural decidability of quantifier-free formula evaluation `QFFormula.eval`. -/
@[expose] def decQFFormulaEval (A : FinRelStruct) (val : ℕ → ℕ) :
    ∀ ψ : QFFormula, Decidable (ψ.eval A val)
  | .top => isTrue trivial
  | .bot => isFalse id
  | .eq x y => inferInstanceAs (Decidable (val x = val y))
  | .rel r xs => inferInstanceAs (Decidable (A.holds r (xs.map val)))
  | .neg ψ => @instDecidableNot _ (decQFFormulaEval A val ψ)
  | .and ψ₁ ψ₂ =>
    @instDecidableAnd _ _ (decQFFormulaEval A val ψ₁) (decQFFormulaEval A val ψ₂)
  | .or ψ₁ ψ₂ =>
    @instDecidableOr _ _ (decQFFormulaEval A val ψ₁) (decQFFormulaEval A val ψ₂)

instance instDecidableQFFormulaEval (A : FinRelStruct) (val : ℕ → ℕ) (ψ : QFFormula) :
    Decidable (ψ.eval A val) :=
  decQFFormulaEval A val ψ

theorem parentInStruct_spec {sig : RelSig} {A : FinRelStruct} (hF : A.IsForestShaped sig)
    {u : ℕ} (hu : u ∈ A.univ) :
    (A.holds 1 [u] → parentInStruct A u = u) ∧
    (¬ A.holds 1 [u] → parentInStruct A u ∈ A.univ ∧ A.holds 0 [parentInStruct A u, u]) := by
  rcases hF.2.1 u hu with ⟨hrt, hnop⟩ | ⟨hnrt, p, hpU, hpr, huniq⟩
  · refine ⟨fun _ => ?_, fun h => False.elim (h hrt)⟩
    unfold parentInStruct
    have hnone : A.univ.find? (fun p => decide ([p, u] ∈ A.rels.getD 0 [])) = none := by
      rw [List.find?_eq_none]
      intro q hq
      exact Bool.eq_false_iff.1 (decide_eq_false (hnop q hq))
    rw [hnone]
  · refine ⟨fun h => False.elim (hnrt h), fun _ => ?_⟩
    unfold parentInStruct
    cases hf : A.univ.find? (fun q => decide ([q, u] ∈ A.rels.getD 0 [])) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.1 hf p hpU
      exact hnone (decide_eq_true hpr)
    | some q =>
      have hqB := List.find?_some hf
      exact ⟨List.mem_of_find?_eq_some hf, of_decide_eq_true hqB⟩

theorem checkForestShaped_eq_true_iff (sig : RelSig) (A : FinRelStruct) :
    checkForestShaped sig A = true ↔ A.IsForestShaped sig := by
  unfold checkForestShaped; simp only [FinRelStruct.IsForestShaped_eq]
  constructor
  · intro h
    simp only [Bool.and_eq_true, checkValidStruct_eq_true_iff, List.all_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq] at h
    obtain ⟨hval, hall⟩ := h
    have hloc : ∀ u ∈ A.univ, (A.holds 1 [u] ∧ ∀ p ∈ A.univ, ¬ A.holds 0 [p, u]) ∨
        (¬ A.holds 1 [u] ∧ ∃ p ∈ A.univ, A.holds 0 [p, u] ∧
          ∀ p' ∈ A.univ, A.holds 0 [p', u] → p' = p) := by
      intro u hu
      obtain ⟨hcond, _⟩ := hall u hu
      by_cases hrt : A.holds 1 [u]
      · left
        have hrt' : [u] ∈ A.rels.getD 1 [] := hrt
        simp only [hrt', ↓reduceIte, List.isEmpty_iff, List.filter_eq_nil_iff,
          decide_eq_true_eq] at hcond
        exact ⟨hrt, hcond⟩
      · right
        have hrt' : [u] ∉ A.rels.getD 1 [] := hrt
        simp only [hrt', ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_filter,
          decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨hne, hun⟩ := hcond
        cases hp : A.univ.filter (fun p => decide ([p, u] ∈ A.rels.getD 0 [])) with
        | nil => exact False.elim (hne hp)
        | cons p ps =>
          have hpm := List.mem_filter.1 (hp ▸ List.mem_cons_self)
          have hpm2 : [p, u] ∈ A.rels.getD 0 [] := of_decide_eq_true hpm.2
          refine ⟨hrt, p, hpm.1, hpm2, fun p' hp' hpr' => ?_⟩
          have h1 := hun p' ⟨hp', hpr'⟩
          rw [hp] at h1
          exact h1
    refine ⟨hval, hloc, depthInStruct A, fun p c hpc => ?_⟩
    -- Show `depthInStruct A p < depthInStruct A c`!
    have hpc_mem : p ∈ A.univ ∧ c ∈ A.univ := by
      by_cases hs0 : 0 < sig.length
      · have hv := (hval.2 0 hs0 [p, c] hpc).2
        exact ⟨hv p List.mem_cons_self, hv c (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exfalso
        have hlen0 : A.rels.length = 0 := by rw [hval.1]; omega
        simp only [FinRelStruct.holds_eq] at hpc
        rw [List.getD_eq_default A.rels [] (by omega)] at hpc
        exact List.not_mem_nil hpc
    have hpar_c : parentInStruct A c = p := by
      rcases hloc c hpc_mem.2 with ⟨_, hnop⟩ | ⟨hnrt, q, hqU, hqr, huniq⟩
      · exact False.elim (hnop p hpc_mem.1 hpc)
      · have hq : p = q := huniq p hpc_mem.1 hpc
        unfold parentInStruct
        cases hf : A.univ.find? (fun x => decide ([x, c] ∈ A.rels.getD 0 [])) with
        | none =>
          exfalso
          exact List.find?_eq_none.1 hf p hpc_mem.1 (decide_eq_true hpc)
        | some x =>
          have hxB := List.find?_some hf
          have hx := huniq x (List.mem_of_find?_eq_some hf) (of_decide_eq_true hxB)
          dsimp only; omega
    have hcnrt : ¬ A.holds 1 [c] := by
      rcases hloc c hpc_mem.2 with ⟨_, hnop⟩ | ⟨hnrt, _⟩
      · exact False.elim (hnop p hpc_mem.1 hpc)
      · exact hnrt
    have hspec_d : ∀ u ∈ A.univ, depthInStruct A u < A.univ.length ∧
        A.holds 1 [(parentInStruct A)^[depthInStruct A u] u] ∧
        ∀ m < depthInStruct A u, ¬ A.holds 1 [(parentInStruct A)^[m] u] := by
      intro u hu
      obtain ⟨_, m, hm, hrtm⟩ := hall u hu
      unfold depthInStruct
      cases hf : (List.range A.univ.length).find?
          (fun j => decide ([(parentInStruct A)^[j] u] ∈ A.rels.getD 1 [])) with
      | none =>
        exfalso
        exact List.find?_eq_none.1 hf m (List.mem_range.2 hm) (decide_eq_true hrtm)
      | some d =>
        have hdB := List.find?_some hf
        refine ⟨List.mem_range.1 (List.mem_of_find?_eq_some hf),
          of_decide_eq_true hdB, fun j hj hrtj => ?_⟩
        obtain ⟨_, r, hr, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hf
        have hrd : r = d := by simpa using hget
        subst hrd
        have hb := hbefore j hj
        simp [FinRelStruct.holds_eq] at hrtj
        simp [hrtj] at hb
    obtain ⟨_, hrtc, hminc⟩ := hspec_d c hpc_mem.2
    obtain ⟨_, hrtp, hminp⟩ := hspec_d p hpc_mem.1
    have hdc_pos : 0 < depthInStruct A c := by
      by_contra h0; have : depthInStruct A c = 0 := by omega
      rw [this] at hrtc; exact hcnrt hrtc
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdc_pos.ne'
    have hrt_pm : A.holds 1 [(parentInStruct A)^[m] p] := by
      rw [← hpar_c, ← Function.iterate_succ_apply, ← hm]; exact hrtc
    have hdp_le : depthInStruct A p ≤ m := by
      by_contra hgt; exact hminp m (by omega) hrt_pm
    omega
  · rintro ⟨hval, hloc, rank, hrank⟩
    simp only [Bool.and_eq_true, checkValidStruct_eq_true_iff, List.all_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq]
    refine ⟨hval, fun u hu => ⟨?_, ?_⟩⟩
    · rcases hloc u hu with ⟨hrt, hnop⟩ | ⟨hnrt, p, hpU, hpr, huniq⟩
      · have hrt' : [u] ∈ A.rels.getD 1 [] := hrt
        simp only [hrt', ↓reduceIte, List.isEmpty_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
        exact hnop
      · have hnrt' : [u] ∉ A.rels.getD 1 [] := hnrt
        simp only [hnrt', ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_filter,
          decide_eq_true_eq, beq_iff_eq]
        have hpr' : [p, u] ∈ A.rels.getD 0 [] := hpr
        refine ⟨fun hnil => List.not_mem_nil (hnil ▸ List.mem_filter.2 ⟨hpU, decide_eq_true hpr'⟩),
          fun p' ⟨hp'U, hpr'⟩ => ?_⟩
        cases hf : A.univ.filter (fun q => decide ([q, u] ∈ A.rels.getD 0 [])) with
        | nil =>
          exfalso; exact List.not_mem_nil (hf ▸ List.mem_filter.2 ⟨hpU, decide_eq_true hpr⟩)
        | cons q qs =>
          have hqm := List.mem_filter.1 (hf ▸ List.mem_cons_self)
          have h1 := huniq p' hp'U hpr'
          have hqm2 : [q, u] ∈ A.rels.getD 0 [] := of_decide_eq_true hqm.2
          have h2 := huniq q hqm.1 hqm2
          simp [h1, h2]
    · -- Prove `(parentInStruct A)^[m] u` reaches a root in `< A.univ.length` steps using `rank`!
      have hF : A.IsForestShaped sig := ⟨hval, hloc, rank, hrank⟩
      have hreach : ∀ r, ∀ v ∈ A.univ, rank v ≤ r →
          ∃ m, A.holds 1 [(parentInStruct A)^[m] v] := by
        intro r; induction r with
        | zero =>
          intro v hv hrv
          by_cases hrt : A.holds 1 [v]
          · exact ⟨0, hrt⟩
          · exfalso
            obtain ⟨_, hpr⟩ := (parentInStruct_spec hF hv).2 hrt
            have := hrank _ _ hpr; omega
        | succ r ih =>
          intro v hv hrv
          by_cases hrt : A.holds 1 [v]
          · exact ⟨0, hrt⟩
          · obtain ⟨hpU, hpr⟩ := (parentInStruct_spec hF hv).2 hrt
            have := hrank _ _ hpr
            obtain ⟨m, hm⟩ := ih _ hpU (by omega)
            exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
      classical
      have hex : ∃ m, A.holds 1 [(parentInStruct A)^[m] u] := hreach (rank u) u hu le_rfl
      let m₀ := Nat.find hex
      have hm₀_rt : A.holds 1 [(parentInStruct A)^[m₀] u] := Nat.find_spec hex
      have hmem : ∀ j ≤ m₀, (parentInStruct A)^[j] u ∈ A.univ := by
        intro j hj; induction j with
        | zero => exact hu
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have hne : ¬ A.holds 1 [(parentInStruct A)^[j] u] := Nat.find_min hex (by omega)
          exact ((parentInStruct_spec hF (ih (by omega))).2 hne).1
      have hrank_dec : ∀ {i j}, i < j → j ≤ m₀ →
          rank ((parentInStruct A)^[j] u) < rank ((parentInStruct A)^[i] u) := by
        intro i j hij hj
        induction j with
        | zero => omega
        | succ j ih =>
          have hne : ¬ A.holds 1 [(parentInStruct A)^[j] u] := Nat.find_min hex (by omega)
          have hstep := hrank _ _ ((parentInStruct_spec hF (hmem j (by omega))).2 hne).2
          rw [Function.iterate_succ_apply']
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hij) with hlt | rfl
          · exact lt_trans hstep (ih hlt (by omega))
          · exact hstep
      have hnodup : ((List.range (m₀ + 1)).map fun j => (parentInStruct A)^[j] u).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hab
        rw [List.mem_range] at ha hb
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Nat.ne_of_lt (hrank_dec hlt (by omega)) (congrArg rank hab.symm)
        · exact Nat.ne_of_lt (hrank_dec hgt (by omega)) (congrArg rank hab)
      have hcard : m₀ + 1 ≤ A.univ.length := by
        calc m₀ + 1 =
              ((List.range (m₀ + 1)).map fun j => (parentInStruct A)^[j] u).length := by simp
          _ = (((List.range (m₀ + 1)).map fun j => (parentInStruct A)^[j] u).toFinset).card :=
              (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ A.univ.toFinset.card := Finset.card_le_card fun x hx => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
              exact List.mem_toFinset.2 (hmem j (by rw [List.mem_range] at hj; omega))
          _ ≤ A.univ.length := List.toFinset_card_le _
      exact ⟨m₀, by omega, hm₀_rt⟩

/-- Decidable token-by-token check for `φ.IsValidFor sig`. -/
@[expose] def checkGuidedValid (sig : RelSig) (φ : ForallGuidedSentence) : Bool :=
  φ.matrix.toTokens.all fun tok =>
    match tok with
    | Sum.inl _ => true
    | Sum.inr (Sum.inl (x, y)) => decide (x < 2 * φ.blocks) && decide (y < 2 * φ.blocks)
    | Sum.inr (Sum.inr (r, xs)) =>
      decide (r < sig.length) && (xs.length == sig.getD r 0) &&
        xs.all fun x => decide (x < 2 * φ.blocks)

theorem checkGuidedValid_eq_true_iff (sig : RelSig) (φ : ForallGuidedSentence) :
    checkGuidedValid sig φ = true ↔ φ.IsValidFor sig := by
  unfold checkGuidedValid; simp only [ForallGuidedSentence.IsValidFor_unfold_eq]
  suffices ∀ ψ : QFFormula, (ψ.toTokens.all fun tok =>
        match tok with
        | Sum.inl _ => true
        | Sum.inr (Sum.inl (x, y)) => decide (x < 2 * φ.blocks) && decide (y < 2 * φ.blocks)
        | Sum.inr (Sum.inr (r, xs)) =>
          decide (r < sig.length) && (xs.length == sig.getD r 0) &&
            xs.all fun x => decide (x < 2 * φ.blocks)) = true ↔
      (ψ.UsesSig sig ∧ ∀ v ∈ ψ.freeVars, v < 2 * φ.blocks) from this φ.matrix
  intro ψ
  induction ψ with
  | top | bot => simp [QFFormula.toTokens_top, QFFormula.toTokens_bot,
    QFFormula.UsesSig_top, QFFormula.UsesSig_bot, QFFormula.freeVars_top, QFFormula.freeVars_bot]
  | eq x y => simp [QFFormula.toTokens_eq, QFFormula.UsesSig_eq, QFFormula.freeVars_eq]
  | rel r xs =>
    simp [QFFormula.toTokens_rel, QFFormula.UsesSig_rel, QFFormula.freeVars_rel,
      List.all_eq_true, and_assoc]
  | neg ψ ih =>
    simpa [QFFormula.toTokens_top, QFFormula.toTokens_bot, QFFormula.toTokens_eq,
      QFFormula.toTokens_rel, QFFormula.toTokens_neg, QFFormula.toTokens_and,
      QFFormula.toTokens_or, QFFormula.UsesSig_top, QFFormula.UsesSig_bot, QFFormula.UsesSig_eq,
      QFFormula.UsesSig_rel, QFFormula.UsesSig_neg, QFFormula.UsesSig_and, QFFormula.UsesSig_or,
      QFFormula.freeVars_top, QFFormula.freeVars_bot, QFFormula.freeVars_eq,
      QFFormula.freeVars_rel, QFFormula.freeVars_neg, QFFormula.freeVars_and,
      QFFormula.freeVars_or] using ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFFormula.toTokens_and, List.all_cons, Bool.true_and, List.all_append,
      Bool.and_eq_true, ih₁, ih₂, QFFormula.UsesSig_and, QFFormula.freeVars_and, List.mem_append]
    exact ⟨fun ⟨⟨u1, f1⟩, ⟨u2, f2⟩⟩ => ⟨⟨u1, u2⟩, fun v h => h.elim (f1 v) (f2 v)⟩,
      fun ⟨⟨u1, u2⟩, f⟩ => ⟨⟨u1, fun v h => f v (Or.inl h)⟩, ⟨u2, fun v h => f v (Or.inr h)⟩⟩⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFFormula.toTokens_or, List.all_cons, Bool.true_and, List.all_append,
      Bool.and_eq_true, ih₁, ih₂, QFFormula.UsesSig_or, QFFormula.freeVars_or, List.mem_append]
    exact ⟨fun ⟨⟨u1, f1⟩, ⟨u2, f2⟩⟩ => ⟨⟨u1, u2⟩, fun v h => h.elim (f1 v) (f2 v)⟩,
      fun ⟨⟨u1, u2⟩, f⟩ => ⟨⟨u1, fun v h => f v (Or.inl h)⟩, ⟨u2, fun v h => f v (Or.inr h)⟩⟩⟩

/-- One step of the reverse-Polish stack evaluator for `QFFormula.toTokens` given atom bitmask. -/
@[expose] def stepMaskToken (tok : QFToken) (bit : Bool) (stk : List Bool) : List Bool :=
  match tok with
  | Sum.inl 0 => true :: stk
  | Sum.inl 1 => false :: stk
  | Sum.inl 2 => match stk with | b :: rest => (!b) :: rest | [] => []
  | Sum.inl 3 => match stk with | b₁ :: b₂ :: rest => (b₁ && b₂) :: rest | _ => []
  | Sum.inl 4 => match stk with | b₁ :: b₂ :: rest => (b₁ || b₂) :: rest | _ => []
  | Sum.inl _ => stk
  | Sum.inr _ => bit :: stk

/-- Range evaluation of `toks[off .. off + len)` in reverse order against atom truth bitmask. -/
@[expose] def evalToksRevRange (toks : List QFToken) (mask off len : ℕ) (stk : List Bool) :
    List Bool :=
  ((List.range len).reverse).foldl
    (fun s i => stepMaskToken (toks.getD (off + i) (Sum.inl 0)) (mask.testBit (off + i)) s) stk

theorem evalToksRevRange_eq (toks : List QFToken) (mask off len : ℕ) (stk : List Bool) :
    evalToksRevRange toks mask off len stk = (
  ((List.range len).reverse).foldl
    (fun s i => stepMaskToken (toks.getD (off + i) (Sum.inl 0)) (mask.testBit (off + i)) s) stk
    ) := rfl

/-- Evaluate a `QFFormula` token list from an atom truth bitmask `mask`. -/
@[expose] def evalToksRev (toks : List QFToken) (mask : ℕ) : Bool :=
  (evalToksRevRange toks mask 0 toks.length []).headD false

theorem evalToksRev_eq (toks : List QFToken) (mask : ℕ) :
    evalToksRev toks mask = ((evalToksRevRange toks mask 0 toks.length []).headD false) := rfl

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc, Nat.add_comm a b]

theorem evalToksRevRange_spec (A : FinRelStruct) (val : ℕ → ℕ) (mask : ℕ) :
    ∀ (ψ : QFFormula) (off : ℕ) (toks : List QFToken) (stk : List Bool),
      (∀ i < ψ.toTokens.length, toks.getD (off + i) (Sum.inl 0) = ψ.toTokens.getD i (Sum.inl 0)) →
      (∀ i < ψ.toTokens.length, (∀ x y, ψ.toTokens.getD i (Sum.inl 0) = .inr (.inl (x, y)) →
          mask.testBit (off + i) = decide (val x = val y)) ∧
        (∀ r xs, ψ.toTokens.getD i (Sum.inl 0) = .inr (.inr (r, xs)) →
          mask.testBit (off + i) = decide (A.holds r (xs.map val)))) →
      evalToksRevRange toks mask off ψ.toTokens.length stk =
        decide (ψ.eval A val) :: stk := by
  intro ψ
  induction ψ with
  | top =>
    intro off toks stk htok _
    have h0 := htok 0 (by simp [QFFormula.toTokens_top])
    simp only [QFFormula.toTokens_top, List.getD_cons_zero, Nat.add_zero] at h0
    simp only [evalToksRevRange, QFFormula.toTokens_top, List.length_singleton, List.range_one,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      Nat.add_zero, h0, stepMaskToken, QFFormula.eval_top]; rfl
  | bot =>
    intro off toks stk htok _
    have h0 := htok 0 (by simp [QFFormula.toTokens_bot])
    simp only [QFFormula.toTokens_bot, List.getD_cons_zero, Nat.add_zero] at h0
    simp only [evalToksRevRange, QFFormula.toTokens_bot, List.length_singleton, List.range_one,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      Nat.add_zero, h0, stepMaskToken, QFFormula.eval_bot]; rfl
  | eq x y =>
    intro off toks stk htok hbit
    have h0 := htok 0 (by simp [QFFormula.toTokens_eq])
    simp only [QFFormula.toTokens_eq, List.getD_cons_zero, Nat.add_zero] at h0
    have hb := (hbit 0 (by simp [QFFormula.toTokens_eq])).1 x y rfl
    simp only [Nat.add_zero] at hb
    simp only [evalToksRevRange, QFFormula.toTokens_eq, List.length_singleton, List.range_one,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      Nat.add_zero, h0, stepMaskToken, hb, QFFormula.eval_eq]; rfl
  | rel r xs =>
    intro off toks stk htok hbit
    have h0 := htok 0 (by simp [QFFormula.toTokens_rel])
    simp only [QFFormula.toTokens_rel, List.getD_cons_zero, Nat.add_zero] at h0
    have hb := (hbit 0 (by simp [QFFormula.toTokens_rel])).2 r xs rfl
    simp only [Nat.add_zero] at hb
    simp only [evalToksRevRange, QFFormula.toTokens_rel, List.length_singleton, List.range_one,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      Nat.add_zero, h0, stepMaskToken, hb, QFFormula.eval_rel]; rfl
  | neg ψ ih =>
    intro off toks stk htok hbit
    have hlen : (QFFormula.neg ψ).toTokens.length = 1 + ψ.toTokens.length := by
      simp [QFFormula.toTokens_neg]; omega
    unfold evalToksRevRange
    rw [hlen, list_range_add 1 ψ.toTokens.length, List.reverse_append, List.foldl_append,
      ← List.map_reverse, List.foldl_map]
    have hrec : ((List.range ψ.toTokens.length).reverse).foldl
        (fun s i => stepMaskToken (toks.getD (off + (i + 1)) (Sum.inl 0))
          (mask.testBit (off + (i + 1))) s) stk =
        evalToksRevRange toks mask (off + 1) ψ.toTokens.length stk := by
      unfold evalToksRevRange
      congr 1; funext s i
      rw [show off + (i + 1) = (off + 1) + i by omega]
    rw [hrec, ih (off + 1) toks stk
      (fun i hi => by
        have h := htok (i + 1) (by simp [QFFormula.toTokens_neg]; omega)
        simpa [QFFormula.toTokens_top, QFFormula.toTokens_bot, QFFormula.toTokens_eq,
          QFFormula.toTokens_rel, QFFormula.toTokens_neg, QFFormula.toTokens_and,
          QFFormula.toTokens_or, show off + (i + 1) = (off + 1) + i by omega] using h)
      (fun i hi => by
        have h := hbit (i + 1) (by simp [QFFormula.toTokens_neg]; omega)
        simpa [QFFormula.toTokens_top, QFFormula.toTokens_bot, QFFormula.toTokens_eq,
          QFFormula.toTokens_rel, QFFormula.toTokens_neg, QFFormula.toTokens_and,
          QFFormula.toTokens_or, show off + (i + 1) = (off + 1) + i by omega] using h)]
    have h0 := htok 0 (by simp [QFFormula.toTokens_neg])
    simp only [QFFormula.toTokens_neg, List.getD_cons_zero, Nat.add_zero] at h0
    simp only [List.range_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, stepMaskToken, QFFormula.eval_neg]
    congr 1
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro off toks stk htok hbit
    have hlen : (QFFormula.and ψ₁ ψ₂).toTokens.length =
        (1 + ψ₁.toTokens.length) + ψ₂.toTokens.length := by
      simp [QFFormula.toTokens_and]; omega
    unfold evalToksRevRange
    rw [hlen, list_range_add (1 + ψ₁.toTokens.length) ψ₂.toTokens.length,
      list_range_add 1 ψ₁.toTokens.length, List.reverse_append, List.reverse_append,
      List.foldl_append, List.foldl_append, ← List.map_reverse, ← List.map_reverse,
      List.foldl_map, List.foldl_map]
    have hrec2 : ((List.range ψ₂.toTokens.length).reverse).foldl
        (fun s i => stepMaskToken (toks.getD (off + (i + (1 + ψ₁.toTokens.length))) (Sum.inl 0))
          (mask.testBit (off + (i + (1 + ψ₁.toTokens.length)))) s) stk =
        evalToksRevRange toks mask (off + 1 + ψ₁.toTokens.length) ψ₂.toTokens.length stk := by
      unfold evalToksRevRange; congr 1; funext s i
      rw [show off + (i + (1 + ψ₁.toTokens.length)) = (off + 1 + ψ₁.toTokens.length) + i by omega]
    rw [hrec2, ih₂ (off + 1 + ψ₁.toTokens.length) toks stk
      (fun i hi => by
        have h := htok (1 + ψ₁.toTokens.length + i) (by simp [QFFormula.toTokens_and]; omega)
        have hg : (QFFormula.and ψ₁ ψ₂).toTokens.getD (1 + ψ₁.toTokens.length + i) (Sum.inl 0) =
            ψ₂.toTokens.getD i (Sum.inl 0) := by
          have hidx : 1 + ψ₁.toTokens.length + i = (ψ₁.toTokens.length + i) + 1 := by omega
          simp only [QFFormula.toTokens_and, hidx, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
            List.getD_eq_getElem _ _ hi]
          simp
        rw [show off + 1 + ψ₁.toTokens.length + i = off + (1 + ψ₁.toTokens.length + i) by omega,
          h, hg])
      (fun i hi => by
        have h := hbit (1 + ψ₁.toTokens.length + i) (by simp [QFFormula.toTokens_and]; omega)
        have hg : (QFFormula.and ψ₁ ψ₂).toTokens.getD (1 + ψ₁.toTokens.length + i) (Sum.inl 0) =
            ψ₂.toTokens.getD i (Sum.inl 0) := by
          have hidx : 1 + ψ₁.toTokens.length + i = (ψ₁.toTokens.length + i) + 1 := by omega
          simp only [QFFormula.toTokens_and, hidx, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
            List.getD_eq_getElem _ _ hi]
          simp
        rw [show off + 1 + ψ₁.toTokens.length + i = off + (1 + ψ₁.toTokens.length + i) by omega,
          ← hg]; exact h)]
    have hrec1 : ((List.range ψ₁.toTokens.length).reverse).foldl
        (fun s i => stepMaskToken (toks.getD (off + (i + 1)) (Sum.inl 0))
          (mask.testBit (off + (i + 1))) s) (decide (ψ₂.eval A val) :: stk) =
        evalToksRevRange toks mask (off + 1) ψ₁.toTokens.length
          (decide (ψ₂.eval A val) :: stk) := by
      unfold evalToksRevRange; congr 1; funext s i
      rw [show off + (i + 1) = (off + 1) + i by omega]
    rw [hrec1, ih₁ (off + 1) toks (decide (ψ₂.eval A val) :: stk)
      (fun i hi => by
        have h := htok (i + 1) (by simp [QFFormula.toTokens_and]; omega)
        have hg : (QFFormula.and ψ₁ ψ₂).toTokens.getD (i + 1) (Sum.inl 0) =
            ψ₁.toTokens.getD i (Sum.inl 0) := by
          simp only [QFFormula.toTokens_and, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
            List.getD_eq_getElem _ _ hi]
        rw [show off + 1 + i = off + (i + 1) by omega, h, hg])
      (fun i hi => by
        have h := hbit (i + 1) (by simp [QFFormula.toTokens_and]; omega)
        have hg : (QFFormula.and ψ₁ ψ₂).toTokens.getD (i + 1) (Sum.inl 0) =
            ψ₁.toTokens.getD i (Sum.inl 0) := by
          simp only [QFFormula.toTokens_and, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
            List.getD_eq_getElem _ _ hi]
        rw [show off + 1 + i = off + (i + 1) by omega, ← hg]; exact h)]
    have h0 := htok 0 (by simp [QFFormula.toTokens_and])
    simp only [QFFormula.toTokens_and, List.getD_cons_zero, Nat.add_zero] at h0
    simp only [List.range_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, stepMaskToken, QFFormula.eval_and]
    congr 1
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro off toks stk htok hbit
    have hlen : (QFFormula.or ψ₁ ψ₂).toTokens.length =
        (1 + ψ₁.toTokens.length) + ψ₂.toTokens.length := by
      simp [QFFormula.toTokens_or]; omega
    unfold evalToksRevRange
    rw [hlen, list_range_add (1 + ψ₁.toTokens.length) ψ₂.toTokens.length,
      list_range_add 1 ψ₁.toTokens.length, List.reverse_append, List.reverse_append,
      List.foldl_append, List.foldl_append, ← List.map_reverse, ← List.map_reverse,
      List.foldl_map, List.foldl_map]
    have hrec2 : ((List.range ψ₂.toTokens.length).reverse).foldl
        (fun s i => stepMaskToken (toks.getD (off + (i + (1 + ψ₁.toTokens.length))) (Sum.inl 0))
          (mask.testBit (off + (i + (1 + ψ₁.toTokens.length)))) s) stk =
        evalToksRevRange toks mask (off + 1 + ψ₁.toTokens.length) ψ₂.toTokens.length stk := by
      unfold evalToksRevRange; congr 1; funext s i
      rw [show off + (i + (1 + ψ₁.toTokens.length)) = (off + 1 + ψ₁.toTokens.length) + i by omega]
    rw [hrec2, ih₂ (off + 1 + ψ₁.toTokens.length) toks stk
      (fun i hi => by
        have h := htok (1 + ψ₁.toTokens.length + i) (by simp [QFFormula.toTokens_or]; omega)
        have hg : (QFFormula.or ψ₁ ψ₂).toTokens.getD (1 + ψ₁.toTokens.length + i) (Sum.inl 0) =
            ψ₂.toTokens.getD i (Sum.inl 0) := by
          have hidx : 1 + ψ₁.toTokens.length + i = (ψ₁.toTokens.length + i) + 1 := by omega
          simp only [QFFormula.toTokens_or, hidx, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
            List.getD_eq_getElem _ _ hi]
          simp
        rw [show off + 1 + ψ₁.toTokens.length + i = off + (1 + ψ₁.toTokens.length + i) by omega,
          h, hg])
      (fun i hi => by
        have h := hbit (1 + ψ₁.toTokens.length + i) (by simp [QFFormula.toTokens_or]; omega)
        have hg : (QFFormula.or ψ₁ ψ₂).toTokens.getD (1 + ψ₁.toTokens.length + i) (Sum.inl 0) =
            ψ₂.toTokens.getD i (Sum.inl 0) := by
          have hidx : 1 + ψ₁.toTokens.length + i = (ψ₁.toTokens.length + i) + 1 := by omega
          simp only [QFFormula.toTokens_or, hidx, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
            List.getD_eq_getElem _ _ hi]
          simp
        rw [show off + 1 + ψ₁.toTokens.length + i = off + (1 + ψ₁.toTokens.length + i) by omega,
          ← hg]; exact h)]
    have hrec1 : ((List.range ψ₁.toTokens.length).reverse).foldl
        (fun s i => stepMaskToken (toks.getD (off + (i + 1)) (Sum.inl 0))
          (mask.testBit (off + (i + 1))) s) (decide (ψ₂.eval A val) :: stk) =
        evalToksRevRange toks mask (off + 1) ψ₁.toTokens.length
          (decide (ψ₂.eval A val) :: stk) := by
      unfold evalToksRevRange; congr 1; funext s i
      rw [show off + (i + 1) = (off + 1) + i by omega]
    rw [hrec1, ih₁ (off + 1) toks (decide (ψ₂.eval A val) :: stk)
      (fun i hi => by
        have h := htok (i + 1) (by simp [QFFormula.toTokens_or]; omega)
        have hg : (QFFormula.or ψ₁ ψ₂).toTokens.getD (i + 1) (Sum.inl 0) =
            ψ₁.toTokens.getD i (Sum.inl 0) := by
          simp only [QFFormula.toTokens_or, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
            List.getD_eq_getElem _ _ hi]
        rw [show off + 1 + i = off + (i + 1) by omega, h, hg])
      (fun i hi => by
        have h := hbit (i + 1) (by simp [QFFormula.toTokens_or]; omega)
        have hg : (QFFormula.or ψ₁ ψ₂).toTokens.getD (i + 1) (Sum.inl 0) =
            ψ₁.toTokens.getD i (Sum.inl 0) := by
          simp only [QFFormula.toTokens_or, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
            List.getD_eq_getElem _ _ hi]
        rw [show off + 1 + i = off + (i + 1) by omega, ← hg]; exact h)]
    have h0 := htok 0 (by simp [QFFormula.toTokens_or])
    simp only [QFFormula.toTokens_or, List.getD_cons_zero, Nat.add_zero] at h0
    simp only [List.range_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, stepMaskToken, QFFormula.eval_or]
    congr 1

/-- Variable list of an atomic `QFToken` (empty for connectives and 0-ary relations). -/
@[expose] def tokVars : QFToken → List ℕ
  | Sum.inl _ => []
  | Sum.inr (Sum.inl (x, y)) => [x, y]
  | Sum.inr (Sum.inr (_, xs)) => xs

theorem tokVars_inl (c : ℕ) : tokVars (Sum.inl c) = [] := rfl
theorem tokVars_eq (x y : ℕ) : tokVars (Sum.inr (Sum.inl (x, y))) = [x, y] := rfl
theorem tokVars_rel (r : ℕ) (xs : List ℕ) : tokVars (Sum.inr (Sum.inr (r, xs))) = xs := rfl

/-- Maximum level `v / 2` among variables in `tok` (`0` if none). -/
@[expose] def tokMaxLevel (tok : QFToken) : ℕ :=
  (tokVars tok).foldl (fun acc v => max acc (v / 2)) 0

theorem tokMaxLevel_eq (tok : QFToken) :
    tokMaxLevel tok = ((tokVars tok).foldl (fun acc v => max acc (v / 2)) 0) := rfl

/-- Minimum level `v / 2` among variables in `tok` (valid when `tokVars tok ≠ []`). -/
@[expose] def tokMinLevel (tok : QFToken) : ℕ :=
  match tokVars tok with
  | [] => 0
  | v :: vs => vs.foldl (fun acc w => min acc (w / 2)) (v / 2)

theorem tokMinLevel_eq (tok : QFToken) :
    tokMinLevel tok = (
  match tokVars tok with
  | [] => 0
  | v :: vs => vs.foldl (fun acc w => min acc (w / 2)) (v / 2)
    ) := rfl

/-- Look up a variable `v` given values `(x_i, y_i)` at level `i` and `(x_j, y_j)` at level `j`. -/
@[expose] def lookupVar2 (i xi yi xj yj v : ℕ) : ℕ :=
  if v / 2 == i then (if v % 2 == 0 then xi else yi)
  else (if v % 2 == 0 then xj else yj)

theorem lookupVar2_eq (i xi yi xj yj v : ℕ) :
    lookupVar2 i xi yi xj yj v = (
  if v / 2 == i then (if v % 2 == 0 then xi else yi)
  else (if v % 2 == 0 then xj else yj)
    ) := rfl

/-- Evaluate an atomic `QFToken` on `A` using the two-level assignment `(i, xi, yi)` and
`(j, xj, yj)`. -/
@[expose] def evalAtom2 (A : FinRelStruct) (tok : QFToken) (i xi yi xj yj : ℕ) : Bool :=
  match tok with
  | Sum.inl _ => false
  | Sum.inr (Sum.inl (v₁, v₂)) =>
    lookupVar2 i xi yi xj yj v₁ == lookupVar2 i xi yi xj yj v₂
  | Sum.inr (Sum.inr (r, xs)) =>
    decide (xs.map (lookupVar2 i xi yi xj yj) ∈ A.rels.getD r [])

theorem evalAtom2_eq (A : FinRelStruct) (tok : QFToken) (i xi yi xj yj : ℕ) :
    evalAtom2 A tok i xi yi xj yj = (
  match tok with
  | Sum.inl _ => false
  | Sum.inr (Sum.inl (v₁, v₂)) =>
    lookupVar2 i xi yi xj yj v₁ == lookupVar2 i xi yi xj yj v₂
  | Sum.inr (Sum.inr (r, xs)) =>
    decide (xs.map (lookupVar2 i xi yi xj yj) ∈ A.rels.getD r [])
    ) := rfl

/-- Check whether `mask` satisfies the unary atom consistency and (if `j = k - 1`) matrix
satisfaction at a forest vertex `u` of depth `j` with chosen `y`. -/
@[expose] def domMaskOk (A : FinRelStruct) (toks : List QFToken) (k j u y mask : ℕ) : Bool :=
  (List.range toks.length).all (fun t =>
    let tok := toks.getD t (Sum.inl 0)
    match tok with
    | Sum.inl _ => !mask.testBit t
    | Sum.inr _ =>
      let ml := tokMaxLevel tok
      let mn := tokMinLevel tok
      if ml > j then !mask.testBit t
      else if (tokVars tok).isEmpty && j == 0 then
        mask.testBit t == evalAtom2 A tok 0 u y u y
      else if !(tokVars tok).isEmpty && ml == j && mn == j then
        mask.testBit t == evalAtom2 A tok j u y u y
      else true) &&
  (if j + 1 == k then evalToksRev toks mask else true)

theorem domMaskOk_eq (A : FinRelStruct) (toks : List QFToken) (k j u y mask : ℕ) :
    domMaskOk A toks k j u y mask = (
  (List.range toks.length).all (fun t =>
    let tok := toks.getD t (Sum.inl 0)
    match tok with
    | Sum.inl _ => !mask.testBit t
    | Sum.inr _ =>
      let ml := tokMaxLevel tok
      let mn := tokMinLevel tok
      if ml > j then !mask.testBit t
      else if (tokVars tok).isEmpty && j == 0 then
        mask.testBit t == evalAtom2 A tok 0 u y u y
      else if !(tokVars tok).isEmpty && ml == j && mn == j then
        mask.testBit t == evalAtom2 A tok j u y u y
      else true) &&
  (if j + 1 == k then evalToksRev toks mask else true)
    ) := rfl

/-- Check whether `(mask_i, mask_j)` satisfies ancestor-descendant inheritance and cross-level
binary atom consistency for ancestor `u_i` (depth `i`, value `y_i`) and descendant `u_j`
(depth `j > i`, value `y_j`). -/
@[expose] def pairMaskOk (A : FinRelStruct) (toks : List QFToken)
    (i ui yi maski j uj yj maskj : ℕ) : Bool :=
  (List.range toks.length).all fun t =>
    let tok := toks.getD t (Sum.inl 0)
    match tok with
    | Sum.inl _ => true
    | Sum.inr _ =>
      let ml := tokMaxLevel tok
      let mn := tokMinLevel tok
      if ml ≤ i then maskj.testBit t == maski.testBit t
      else if !(tokVars tok).isEmpty && mn == i && ml == j then
        maskj.testBit t == evalAtom2 A tok i ui yi uj yj
      else true

theorem pairMaskOk_eq (A : FinRelStruct) (toks : List QFToken) (i ui yi maski j uj yj maskj : ℕ) :
    pairMaskOk A toks i ui yi maski j uj yj maskj = (
  (List.range toks.length).all fun t =>
    let tok := toks.getD t (Sum.inl 0)
    match tok with
    | Sum.inl _ => true
    | Sum.inr _ =>
      let ml := tokMaxLevel tok
      let mn := tokMinLevel tok
      if ml ≤ i then maskj.testBit t == maski.testBit t
      else if !(tokVars tok).isEmpty && mn == i && ml == j then
        maskj.testBit t == evalAtom2 A tok i ui yi uj yj
      else true
    ) := rfl

/-- Trivial YES instance of `BinCSPTD`. -/
@[expose] def yesBinCSPTD : BinCSPTDInstance :=
  ⟨⟨⟨[], []⟩, [], []⟩, ⟨[], 0⟩⟩

theorem yesBinCSPTD_eq :
    yesBinCSPTD = (⟨⟨⟨[], []⟩, [], []⟩, ⟨[], 0⟩⟩) := rfl

/-- Trivial NO instance of `BinCSPTD`. -/
@[expose] def noBinCSPTD : BinCSPTDInstance :=
  ⟨⟨⟨[0], []⟩, [], []⟩, ⟨[], 0⟩⟩

theorem noBinCSPTD_eq :
    noBinCSPTD = (⟨⟨⟨[0], []⟩, [], []⟩, ⟨[], 0⟩⟩) := rfl

theorem yesBinCSPTD_mem : yesBinCSPTD ∈ BinCSPTD :=
  ⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h)⟩,
    fun _ => 0, fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h)⟩

theorem noBinCSPTD_not_mem : noBinCSPTD ∉ BinCSPTD := by
  intro ⟨⟨_, hreach, _⟩, _⟩
  obtain ⟨m, hm, _⟩ := hreach 0 List.mem_cons_self
  exact Nat.not_lt_zero m hm

/-- Evaluate a `k = 0` valid sentence directly using `evalToksRev`. -/
@[expose] def evalClosedSentence (A : FinRelStruct) (toks : List QFToken) : Bool :=
  let mask := ((List.range toks.length).map fun t =>
    match toks.getD t (Sum.inl 0) with
    | Sum.inr (Sum.inr (r, _)) => if decide ([] ∈ A.rels.getD r []) then 2 ^ t else 0
    | _ => 0).sum
  evalToksRev toks mask

theorem evalClosedSentence_eq (A : FinRelStruct) (toks : List QFToken) :
    evalClosedSentence A toks = (
  let mask := ((List.range toks.length).map fun t =>
    match toks.getD t (Sum.inl 0) with
    | Sum.inr (Sum.inr (r, _)) => if decide ([] ∈ A.rels.getD r []) then 2 ^ t else 0
    | _ => 0).sum
  evalToksRev toks mask
    ) := rfl

/-- Direct reduction `ForestFOMC sig → BinCSPTD` for any forest binary signature `sig`
(Section 4.2 `(2) ⇒ (1)`). -/
@[expose] def forestFOMCToBinCSPTD (sig : RelSig) (I : ForestFOMCInstance) : BinCSPTDInstance :=
  let A := I.struct
  let φ := I.sentence
  if !checkForestShaped sig A || !checkGuidedValid sig φ then noBinCSPTD
  else
    let k := φ.blocks
    let toks := φ.matrix.toTokens
    if k == 0 then
      if evalClosedSentence A toks then yesBinCSPTD else noBinCSPTD
    else
      let U := A.univ
      if U.isEmpty then yesBinCSPTD
      else
        let n := U.length
        let m := toks.length
        let pow2m := 2 ^ m
        let uniqueV := ((List.range n).filter fun i =>
          firstIdxOf U (U.getD i 0) == i && decide (depthInStruct A (U.getD i 0) < k)).map
          fun i => U.getD i 0
        let parents := uniqueV.map fun u => (u, parentInStruct A u)
        let edges := uniqueV.flatMap fun u =>
          let du := depthInStruct A u
          (List.range du).map fun step => ((parentInStruct A)^[step + 1] u, u)
        let domains := (List.range (uniqueV.length * n * pow2m)).flatMap fun idx =>
          let uIdx := idx / (n * pow2m)
          let rem := idx % (n * pow2m)
          let yIdx := rem / pow2m
          let mask := rem % pow2m
          let u := uniqueV.getD uIdx 0
          let y := U.getD yIdx 0
          if domMaskOk A toks k (depthInStruct A u) u y mask then
            [(u, yIdx * pow2m + mask)]
          else []
        let constraints :=
          (List.range (uniqueV.length * k * n * pow2m * n * pow2m)).flatMap fun idx =>
            let mask2 := idx % pow2m
            let r1 := idx / pow2m
            let y2Idx := r1 % n
            let r2 := r1 / n
            let mask1 := r2 % pow2m
            let r3 := r2 / pow2m
            let y1Idx := r3 % n
            let r4 := r3 / n
            let step := r4 % k
            let uIdx := r4 / k
            let u2 := uniqueV.getD uIdx 0
            let d2 := depthInStruct A u2
            if step < d2 then
              let u1 := (parentInStruct A)^[step + 1] u2
              let d1 := d2 - (step + 1)
              let y1 := U.getD y1Idx 0
              let y2 := U.getD y2Idx 0
              if domMaskOk A toks k d1 u1 y1 mask1 &&
                 domMaskOk A toks k d2 u2 y2 mask2 &&
                 pairMaskOk A toks d1 u1 y1 mask1 d2 u2 y2 mask2 then
                [((u1, u2), (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2))]
              else []
            else []
        ⟨⟨⟨uniqueV, edges⟩, domains, constraints⟩, ⟨parents, k⟩⟩

theorem forestFOMCToBinCSPTD_eq (sig : RelSig) (I : ForestFOMCInstance) :
    forestFOMCToBinCSPTD sig I = (
  let A := I.struct
  let φ := I.sentence
  if !checkForestShaped sig A || !checkGuidedValid sig φ then noBinCSPTD
  else
    let k := φ.blocks
    let toks := φ.matrix.toTokens
    if k == 0 then
      if evalClosedSentence A toks then yesBinCSPTD else noBinCSPTD
    else
      let U := A.univ
      if U.isEmpty then yesBinCSPTD
      else
        let n := U.length
        let m := toks.length
        let pow2m := 2 ^ m
        let uniqueV := ((List.range n).filter fun i =>
          firstIdxOf U (U.getD i 0) == i && decide (depthInStruct A (U.getD i 0) < k)).map
          fun i => U.getD i 0
        let parents := uniqueV.map fun u => (u, parentInStruct A u)
        let edges := uniqueV.flatMap fun u =>
          let du := depthInStruct A u
          (List.range du).map fun step => ((parentInStruct A)^[step + 1] u, u)
        let domains := (List.range (uniqueV.length * n * pow2m)).flatMap fun idx =>
          let uIdx := idx / (n * pow2m)
          let rem := idx % (n * pow2m)
          let yIdx := rem / pow2m
          let mask := rem % pow2m
          let u := uniqueV.getD uIdx 0
          let y := U.getD yIdx 0
          if domMaskOk A toks k (depthInStruct A u) u y mask then
            [(u, yIdx * pow2m + mask)]
          else []
        let constraints :=
          (List.range (uniqueV.length * k * n * pow2m * n * pow2m)).flatMap fun idx =>
            let mask2 := idx % pow2m
            let r1 := idx / pow2m
            let y2Idx := r1 % n
            let r2 := r1 / n
            let mask1 := r2 % pow2m
            let r3 := r2 / pow2m
            let y1Idx := r3 % n
            let r4 := r3 / n
            let step := r4 % k
            let uIdx := r4 / k
            let u2 := uniqueV.getD uIdx 0
            let d2 := depthInStruct A u2
            if step < d2 then
              let u1 := (parentInStruct A)^[step + 1] u2
              let d1 := d2 - (step + 1)
              let y1 := U.getD y1Idx 0
              let y2 := U.getD y2Idx 0
              if domMaskOk A toks k d1 u1 y1 mask1 &&
                 domMaskOk A toks k d2 u2 y2 mask2 &&
                 pairMaskOk A toks d1 u1 y1 mask1 d2 u2 y2 mask2 then
                [((u1, u2), (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2))]
              else []
            else []
        ⟨⟨⟨uniqueV, edges⟩, domains, constraints⟩, ⟨parents, k⟩⟩
    ) := rfl

theorem testBit_sum_pow2 (f : ℕ → Bool) :
    ∀ (m t : ℕ), (((List.range m).map fun i => if f i then 2 ^ i else 0).sum).testBit t =
        (decide (t < m) && f t) := by
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    set S := ((List.range m).map fun i => if f i then 2 ^ i else 0).sum
    have hS_lt : S < 2 ^ m := by
      clear ih
      suffices ∀ r, ((List.range r).map fun i => if f i then 2 ^ i else 0).sum < 2 ^ r from this m
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, pow_succ]
        split_ifs <;> omega
    by_cases hfm : f m = true
    · simp only [hfm, ↓reduceIte]
      have hdisj : S + 2 ^ m = S ||| 2 ^ m := by
        rw [show S + 2 ^ m = 2 ^ m * 1 + S by omega, Nat.two_pow_add_eq_or_of_lt hS_lt,
          Nat.mul_one, Nat.or_comm]
      rw [hdisj, Nat.testBit_or, ih t, Nat.testBit_two_pow]
      by_cases ht : t < m
      · have hne : m ≠ t := by omega
        have ht' : t < m + 1 := by omega
        simp [ht, ht', hne]
      · by_cases htm : t = m
        · subst htm; simp [hfm]
        · have hlt' : ¬ t < m + 1 := by omega
          have hne : m ≠ t := by omega
          simp [ht, hlt', hne]
    · have hff : f m = false := Bool.eq_false_iff.2 hfm
      simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih t]
      by_cases htm : t = m
      · subst htm; simp [hff]
      · have heq : decide (t < m) = decide (t < m + 1) :=
          Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; omega)
        rw [heq]

theorem sum_pow2_lt (f : ℕ → Bool) (m : ℕ) :
    ((List.range m).map fun i => if f i then 2 ^ i else 0).sum < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, pow_succ]
    split_ifs <;> omega

theorem tokVars_length_le_two {sig : RelSig} (hbin : IsBinarySig sig)
    {φ : ForallGuidedSentence} (hval : φ.IsValidFor sig)
    {t : ℕ} (ht : t < φ.matrix.toTokens.length) :
    (tokVars (φ.matrix.toTokens.getD t (Sum.inl 0))).length ≤ 2 := by
  have hall := (checkGuidedValid_eq_true_iff sig φ).2 hval
  unfold checkGuidedValid at hall
  rw [List.all_eq_true] at hall
  have htok := hall (φ.matrix.toTokens.getD t (Sum.inl 0))
    (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
  cases h : φ.matrix.toTokens.getD t (Sum.inl 0) with
  | inl _ => simp [tokVars]
  | inr s =>
    cases s with
    | inl p => simp [tokVars]
    | inr p =>
      rcases p with ⟨r, xs⟩
      rw [h] at htok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htok
      simp only [tokVars, htok.1.2]
      have hmem : sig.getD r 0 ∈ sig := by
        rw [List.getD_eq_getElem sig 0 htok.1.1]; exact List.getElem_mem htok.1.1
      exact hbin _ hmem

theorem evalAtom2_eq_of_levels {A : FinRelStruct} {val : ℕ → ℕ}
    {tok : QFToken} {i j ui yi uj yj : ℕ}
    (hlevels : ∀ v ∈ tokVars tok, v / 2 = i ∨ v / 2 = j)
    (hi : val (2 * i) = ui ∧ val (2 * i + 1) = yi)
    (hj : val (2 * j) = uj ∧ val (2 * j + 1) = yj) :
    (∀ x y, tok = .inr (.inl (x, y)) →
      evalAtom2 A tok i ui yi uj yj = decide (val x = val y)) ∧
    (∀ r xs, tok = .inr (.inr (r, xs)) →
      evalAtom2 A tok i ui yi uj yj = decide (A.holds r (xs.map val))) := by
  have hlu : ∀ v ∈ tokVars tok, lookupVar2 i ui yi uj yj v = val v := by
    intro v hv
    unfold lookupVar2
    rcases hlevels v hv with hvi | hvj
    · simp only [hvi, beq_self_eq_true, ↓reduceIte]
      by_cases hm : v % 2 = 0
      · have : v = 2 * i := by omega
        simp [this, hi.1]
      · have : v = 2 * i + 1 := by omega
        simp [this, hi.2]
    · by_cases hvi : v / 2 = i
      · simp only [hvi, beq_self_eq_true, ↓reduceIte]
        by_cases hm : v % 2 = 0
        · have : v = 2 * i := by omega
          simp [this, hi.1]
        · have : v = 2 * i + 1 := by omega
          simp [this, hi.2]
      · have hbf : (v / 2 == i) = false := beq_eq_false_iff_ne.2 hvi
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hm : v % 2 = 0
        · have : v = 2 * j := by omega
          simp [this, hj.1]
        · have : v = 2 * j + 1 := by omega
          simp [this, hj.2]
  constructor
  · intro x y htok
    subst htok
    simp only [evalAtom2]
    rw [hlu x (by simp [tokVars]), hlu y (by simp [tokVars])]
    exact Bool.eq_iff_iff.2 (by simp)
  · intro r xs htok
    subst htok
    simp only [evalAtom2]
    have hmap : xs.map (lookupVar2 i ui yi uj yj) = xs.map val :=
      List.map_congr_left fun v hv => hlu v hv
    rw [hmap]; rfl

theorem tokLevels_two {tok : QFToken} (hlen : (tokVars tok).length ≤ 2) :
    ∀ v ∈ tokVars tok, v / 2 = tokMinLevel tok ∨ v / 2 = tokMaxLevel tok := by
  intro v hv
  unfold tokMinLevel tokMaxLevel
  cases hvs : tokVars tok with
  | nil => rw [hvs] at hv; exact False.elim (List.not_mem_nil hv)
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hvs] at hv; simp only [List.mem_singleton] at hv; subst hv
      simp
    | cons b rest' =>
      cases rest' with
      | nil =>
        rw [hvs] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
        rcases hv with rfl | rfl
        · by_cases h : v / 2 ≤ b / 2
          · left; omega
          · right; omega
        · by_cases h : a / 2 ≤ v / 2
          · right; omega
          · left; omega
      | cons c rest'' => rw [hvs] at hlen; simp at hlen

theorem tokMinLevel_le_maxLevel {tok : QFToken} :
    tokMinLevel tok ≤ tokMaxLevel tok := by
  unfold tokMinLevel tokMaxLevel
  cases hvs : tokVars tok with
  | nil => simp
  | cons a rest =>
    have h1 : ∀ (l : List ℕ) (acc₁ acc₂ : ℕ), acc₁ ≤ acc₂ →
        l.foldl (fun acc w => min acc (w / 2)) acc₁ ≤
          l.foldl (fun acc w => max acc (w / 2)) acc₂ := by
      intro l; induction l with
      | nil => intro _ _ h; exact h
      | cons x xs ih =>
        intro a₁ a₂ h; simp only [List.foldl_cons]
        exact ih _ _ (le_trans (Nat.min_le_left _ _) (le_trans h (Nat.le_max_left _ _)))
    exact h1 rest (a / 2) (max 0 (a / 2)) (Nat.le_max_right _ _)


end

end Papers.arxiv_2208_12543
