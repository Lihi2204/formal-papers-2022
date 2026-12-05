module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05791.CLKIDDefs

import Papers.arxiv_2203_05791.ProofSystem
import Papers.arxiv_2203_05791.CLKIDEqElim
import Papers.arxiv_2203_05791.CyclicProofExample
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Translations Between `Cℬ^ω`, `CLKID`, and `CLKID^ω_a`

This file establishes the translations linking the atomic cyclic proof system `Cℬ^ω` with the full
first-order cyclic proof systems `CLKID` and `CLKID^ω_a` (denoted `\CLKIDa` in the paper, i.e.,
`CLKID^ω_a` with the weakened left equality rule `(=L')`):
1. Every `Cℬ^ω` proof lifts to a `CLKID` proof of the corresponding atomic sequent, yielding
   provability of `TeF(s) ⊢ FsT(e)` in `CLKID`.
2. Every cut-free `CLKID^ω_a` proof (and hence, via `clkid_cutFree_to_clkida_cutFree`, every
   cut-free `CLKID` proof) of an atomic sequent collapses to a cut-free `Cℬ^ω` proof of the same
   sequent.
3. Unconditional positive cut-free witness theorems inhabit `CutFreeProvableCLKID`,
   `CutFreeProvableCLKIDa`, `ProvableCLKIDa`, and `CutFreeProvableCBaseOm` on the atomic sequent
   `x₀ = e ⊢ TeF(x₀)`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.05791».clkidRootSequent`: the counterexample sequent `TeF(s) ⊢ FsT(e)`
  embedded in `CLKID`.
- `Papers.«arxiv-2203.05791».cbaseom_to_clkid`: lifting `Cℬ^ω` proofs to `CLKID`.
- `Papers.«arxiv-2203.05791».provable_clkid_tef_s_fst_e`: `TeF(s) ⊢ FsT(e)` is provable in `CLKID`.
- `Papers.«arxiv-2203.05791».clkida_cutFree_to_cbaseom_cutFree`: collapse of cut-free `CLKID^ω_a`
  proofs of atomic sequents to cut-free `Cℬ^ω` proofs.
- `Papers.«arxiv-2203.05791».clkid_cutFree_to_cbaseom_cutFree`: collapse of cut-free `CLKID`
  proofs of atomic sequents to cut-free `Cℬ^ω` proofs.
- `Papers.«arxiv-2203.05791».counterexEqWitnessSequent`,
  `Papers.«arxiv-2203.05791».cutFree_provable_clkid_witness`,
  `Papers.«arxiv-2203.05791».cutFree_provable_clkida_witness`,
  `Papers.«arxiv-2203.05791».provable_clkida_witness`,
  `Papers.«arxiv-2203.05791».cutFree_provable_cbaseom_witness`: unconditional positive witnesses for
  `x₀ = e ⊢ TeF(x₀)`.

## Source correspondence

- `proof-system.tex` (§3.1 for `(=L')`),
  `unary_counter_example.tex` (§4.3, `cor:main`,
  `cor:cut-elimination-and-arity`), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-! ### Fresh Variable Utilities and Term Variable Lemmas -/

private theorem exists_gt_of_finite {s : Set ℕ} (hs : s.Finite) :
    ∃ N : ℕ, ∀ v ∈ s, v < N := by
  rcases hs.bddAbove with ⟨N, hN⟩
  exact ⟨N + 1, fun v hv ↦ Nat.lt_succ_of_le (hN hv)⟩

private noncomputable def freshAbove (s : Set ℕ) (hs : s.Finite) : ℕ :=
  Classical.choose (exists_gt_of_finite hs)

private theorem lt_freshAbove {s : Set ℕ} (hs : s.Finite) {v : ℕ} (hv : v ∈ s) :
    v < freshAbove s hs :=
  Classical.choose_spec (exists_gt_of_finite hs) v hv

private theorem mem_termVars_subst {L : FirstOrder.Language} {α β : Type*}
    (t : L.Term α) (θ : α → L.Term β) {v : β} :
    v ∈ termVars (t.subst θ) ↔ ∃ w ∈ termVars t, v ∈ termVars (θ w) := by
  induction t with
  | var a => simp
  | func f ts ih =>
    simp only [Language.Term.subst, termVars_func, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, w, hw, hv⟩ ↦ ⟨w, ⟨i, hw⟩, hv⟩, fun ⟨w, ⟨i, hw⟩, hv⟩ ↦ ⟨i, w, hw, hv⟩⟩

private theorem mem_freeVars_subst {S : InductiveSignature} {α β : Type*}
    (a : BaseFormula S α) (θ : α → S.toLanguage.Term β) {v : β} :
    v ∈ (a.subst θ).freeVars ↔ ∃ w ∈ a.freeVars, v ∈ termVars (θ w) := by
  cases a with
  | eq t₁ t₂ =>
    simp only [BaseFormula.subst_eq, BaseFormula.freeVars_eq, Set.mem_union, mem_termVars_subst]
    exact ⟨fun h ↦ h.elim (fun ⟨w, hw, hv⟩ ↦ ⟨w, Or.inl hw, hv⟩)
        (fun ⟨w, hw, hv⟩ ↦ ⟨w, Or.inr hw, hv⟩),
      fun ⟨w, hw, hv⟩ ↦ hw.elim (fun h ↦ Or.inl ⟨w, h, hv⟩) (fun h ↦ Or.inr ⟨w, h, hv⟩)⟩
  | ordPred Q ts =>
    simp only [BaseFormula.subst_ordPred, BaseFormula.freeVars_ordPred, Set.mem_iUnion,
      mem_termVars_subst]
    exact ⟨fun ⟨i, w, hw, hv⟩ ↦ ⟨w, ⟨i, hw⟩, hv⟩, fun ⟨w, ⟨i, hw⟩, hv⟩ ↦ ⟨i, w, hw, hv⟩⟩
  | indPred P ts =>
    simp only [BaseFormula.subst_indPred, BaseFormula.freeVars_indPred, Set.mem_iUnion,
      mem_termVars_subst]
    exact ⟨fun ⟨i, w, hw, hv⟩ ↦ ⟨w, ⟨i, hw⟩, hv⟩, fun ⟨w, ⟨i, hw⟩, hv⟩ ↦ ⟨i, w, hw, hv⟩⟩

/-! ### Lifting `Cℬ^ω` Proofs to `CLKID` -/

/-- The counterexample sequent `TeF(s) ⊢ FsT(e)` embedded in `CLKID`. -/
def clkidRootSequent : Sequent (CLKIDFormula counterexSig) :=
  rootSequent.map CLKIDFormula.atom

theorem clkidRootSequent_def : clkidRootSequent = rootSequent.map CLKIDFormula.atom := by
  rfl

private theorem eqAvoid_finite {S : InductiveSignature} (seq : Sequent (BaseFormula S ℕ))
    (x y : ℕ) (t u : S.toLanguage.Term ℕ) :
    (({x, y} : Set ℕ) ∪ seq.freeVars ∪ termVars t ∪ termVars u).Finite :=
  (((Set.finite_singleton y).insert x).union seq.freeVars_finite).union
    (termVars_finite t) |>.union (termVars_finite u)

private noncomputable def eqFreshBase {S : InductiveSignature} (seq : Sequent (BaseFormula S ℕ))
    (x y : ℕ) (t u : S.toLanguage.Term ℕ) : ℕ :=
  freshAbove (({x, y} : Set ℕ) ∪ seq.freeVars ∪ termVars t ∪ termVars u)
    (eqAvoid_finite seq x y t u)

private noncomputable def liftRule {S : InductiveSignature} {Φ : IndDefSet S}
    (seq : Sequent (BaseFormula S ℕ)) : RuleApp S Φ → CLKIDRuleApp S Φ
  | .axiomRule => .axiomRule
  | .weak => .weak
  | .cut φ => .cut (.atom φ)
  | .subst θ => .subst θ
  | .eqLa x y t u =>
      let n := eqFreshBase seq x y t u
      .eqLeft n (n + 1) t u
  | .eqR t => .eqR t
  | .indR P idx args => .indR P idx args
  | .caseRule P args fresh => .caseRule P args fresh

private noncomputable def liftNodeRule {S : InductiveSignature} {Φ : IndDefSet S}
    (seq : Sequent (BaseFormula S ℕ)) : NodeRule S Φ → CLKIDNodeRule S Φ
  | .bud => .bud
  | .rule r => .rule (liftRule seq r)

private def renameXY {S : InductiveSignature} (x y x' y' : ℕ) : ℕ → S.toLanguage.Term ℕ :=
  fun z ↦ if z = x then .var x' else if z = y then .var y' else .var z

private theorem subst_renameXY_swap {S : InductiveSignature} {x y x' y' : ℕ}
    {t u : S.toLanguage.Term ℕ} (hxy' : x' ≠ y') (a : BaseFormula S ℕ)
    (hx' : x' ∉ a.freeVars) (hy' : y' ∉ a.freeVars) :
    (a.subst (renameXY x y x' y')).subst (swapSubst x' y' t u) =
      a.subst (swapSubst x y t u) := by
  rw [BaseFormula.subst_comp]
  refine BaseFormula.subst_congr fun z hz ↦ ?_
  have hzx' : z ≠ x' := fun h ↦ hx' (h ▸ hz)
  have hzy' : z ≠ y' := fun h ↦ hy' (h ▸ hz)
  by_cases hzx : z = x
  · simp [renameXY, hzx]
  · by_cases hzy : z = y
    · have hyx : y ≠ x := hzy ▸ hzx
      simp [renameXY, hzy, hyx, hxy'.symm]
    · simp [renameXY, hzx, hzy, hzx', hzy']

private theorem liftRule_valid {S : InductiveSignature} {Φ : IndDefSet S}
    {r : RuleApp S Φ} {prems : List (Sequent (BaseFormula S ℕ))}
    {concl : Sequent (BaseFormula S ℕ)} (h : RuleInstance S Φ r prems concl) :
    CLKIDRuleInstance .eqL S Φ (liftRule concl r) (prems.map (Sequent.map CLKIDFormula.atom))
      (concl.map CLKIDFormula.atom) := by
  cases r with
  | axiomRule =>
    rw [ruleInstance_axiom] at h
    rw [liftRule, clkidRuleInstance_axiom]
    rcases h with ⟨rfl, ⟨a, ha₁, ha₂⟩⟩
    exact ⟨rfl, ⟨.atom a, by rw [Sequent.map_ant]; exact Set.mem_image_of_mem _ ha₁,
      by rw [Sequent.map_suc]; exact Set.mem_image_of_mem _ ha₂⟩⟩
  | weak =>
    rw [ruleInstance_weak] at h
    rw [liftRule, clkidRuleInstance_weak]
    rcases h with ⟨prem, rfl, hant, hsuc⟩
    exact ⟨prem.map .atom, rfl, by rw [Sequent.map_ant, Sequent.map_ant]; exact Set.image_mono hant,
      by rw [Sequent.map_suc, Sequent.map_suc]; exact Set.image_mono hsuc⟩
  | cut φ =>
    rw [ruleInstance_cut] at h
    rw [liftRule, clkidRuleInstance_cut]
    rcases h with ⟨p₁, p₂, rfl, h1a, h1s, h2a, h2s⟩
    refine ⟨p₁.map .atom, p₂.map .atom, rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [h1a, h1s, h2a, h2s, Set.image_insert_eq]
  | subst θ =>
    rw [ruleInstance_subst] at h
    rw [liftRule, clkidRuleInstance_subst]
    rcases h with ⟨prem, rfl, rfl⟩
    exact ⟨prem.map .atom, rfl, (CLKIDFormula.seqSubst_map_atom θ prem).symm⟩
  | eqLa x y t u =>
    rw [ruleInstance_eqLa] at h
    rw [liftRule, clkidRuleInstance_eqLeft_eqL]
    rcases h with ⟨prem, rfl, base, hca, hcs, hpa, hps⟩
    set n := eqFreshBase concl x y t u
    have hgt : ∀ v ∈ ({x, y} : Set ℕ) ∪ concl.freeVars ∪ termVars t ∪ termVars u, v < n :=
      fun v hv ↦ lt_freshAbove (eqAvoid_finite concl x y t u) hv
    have hneq_xy : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
    have hnx : n ≠ x := Nat.ne_of_gt (hgt x (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
    have hny : n ≠ y := Nat.ne_of_gt (hgt y (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    have hn1x : n + 1 ≠ x := Nat.ne_of_gt (Nat.lt_succ_of_lt
      (hgt x (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
    have hn1y : n + 1 ≠ y := Nat.ne_of_gt (Nat.lt_succ_of_lt
      (hgt y (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    have hnt : ∀ v ∈ termVars t, v ≠ n ∧ v ≠ n + 1 := fun v hv ↦ by
      have hlt := hgt v (Or.inl (Or.inr hv))
      omega
    have hnu : ∀ v ∈ termVars u, v ≠ n ∧ v ≠ n + 1 := fun v hv ↦ by
      have hlt := hgt v (Or.inr hv)
      omega
    have heq_tu_subst : ∀ t' u',
        (BaseFormula.eq t u).subst (swapSubst n (n + 1) t' u') = .eq t u := by
      intro t' u'
      rw [BaseFormula.subst_eq]
      congr 1
      · refine (term_subst_congr fun v hv ↦ ?_).trans (term_subst_id t)
        have ⟨h1, h2⟩ := hnt v hv
        simp [h1, h2]
      · refine (term_subst_congr fun v hv ↦ ?_).trans (term_subst_id u)
        have ⟨h1, h2⟩ := hnu v hv
        simp [h1, h2]
    have hbase_not_mem : ∀ a, (a ∈ base.ant ∨ a ∈ base.suc) →
        n ∉ a.freeVars ∧ n + 1 ∉ a.freeVars := by
      intro a ha
      constructor <;> intro hmem
      · have hsub : n ∈ (a.subst (swapSubst x y t u)).freeVars := by
          rw [mem_freeVars_subst]
          exact ⟨n, hmem, by simp [hnx, hny]⟩
        have hconcl : n ∈ concl.freeVars := by
          rw [Sequent.mem_freeVars]
          rcases ha with ha | ha
          · exact Or.inl ⟨_, hca.symm ▸ Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha), hsub⟩
          · exact Or.inr ⟨_, hcs.symm ▸ Set.mem_image_of_mem _ ha, hsub⟩
        exact Nat.lt_irrefl n (hgt n (Or.inl (Or.inl (Or.inr hconcl))))
      · have hsub : n + 1 ∈ (a.subst (swapSubst x y t u)).freeVars := by
          rw [mem_freeVars_subst]
          exact ⟨n + 1, hmem, by simp [hn1x, hn1y]⟩
        have hconcl : n + 1 ∈ concl.freeVars := by
          rw [Sequent.mem_freeVars]
          rcases ha with ha | ha
          · exact Or.inl ⟨_, hca.symm ▸ Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha), hsub⟩
          · exact Or.inr ⟨_, hcs.symm ▸ Set.mem_image_of_mem _ ha, hsub⟩
        have hlt := hgt (n + 1) (Or.inl (Or.inl (Or.inr hconcl)))
        omega
    let base' : Sequent (CLKIDFormula S) :=
      { ant := insert (.atom (.eq t u))
          (CLKIDFormula.atom '' (BaseFormula.subst (renameXY x y n (n + 1)) '' base.ant))
        suc := CLKIDFormula.atom '' (BaseFormula.subst (renameXY x y n (n + 1)) '' base.suc)
        ant_finite := ((base.ant_finite.image _).image _).insert _
        suc_finite := (base.suc_finite.image _).image _ }
    refine ⟨prem.map .atom, rfl, base', ?_, ?_, ?_, ?_⟩
    · ext φ
      rw [Sequent.map_ant, hca, Set.image_insert_eq]
      simp only [base', Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (rfl | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨.atom (a.subst (renameXY x y n (n + 1))),
            Or.inr ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          have ⟨h1, h2⟩ := hbase_not_mem a (Or.inl ha)
          rw [CLKIDFormula.subst_atom, subst_renameXY_swap hneq_xy a h1 h2]
      · rintro (rfl | ⟨ψ, rfl | ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl (by rw [CLKIDFormula.subst_atom, heq_tu_subst])
        · have ⟨h1, h2⟩ := hbase_not_mem a (Or.inl ha)
          exact Or.inr ⟨_, ⟨a, ha, rfl⟩,
            ((CLKIDFormula.subst_atom _ _).trans
              (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))).symm⟩
    · ext φ
      simp only [Sequent.map_suc, hcs, base', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have ⟨h1, h2⟩ := hbase_not_mem a (Or.inr ha)
        exact ⟨.atom (a.subst (renameXY x y n (n + 1))), ⟨_, ⟨a, ha, rfl⟩, rfl⟩,
          (CLKIDFormula.subst_atom _ _).trans (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        have ⟨h1, h2⟩ := hbase_not_mem a (Or.inr ha)
        exact ⟨_, ⟨a, ha, rfl⟩,
          ((CLKIDFormula.subst_atom _ _).trans
            (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))).symm⟩
    · ext φ
      rw [Sequent.map_ant, hpa, Set.image_insert_eq]
      simp only [base', Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (rfl | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
        · exact ⟨.atom (.eq t u), Or.inl rfl, by rw [CLKIDFormula.subst_atom, heq_tu_subst]⟩
        · have ⟨h1, h2⟩ := hbase_not_mem a (Or.inl ha)
          exact ⟨.atom (a.subst (renameXY x y n (n + 1))), Or.inr ⟨_, ⟨a, ha, rfl⟩, rfl⟩,
            (CLKIDFormula.subst_atom _ _).trans (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))⟩
      · rintro ⟨ψ, rfl | ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl (by rw [CLKIDFormula.subst_atom, heq_tu_subst])
        · have ⟨h1, h2⟩ := hbase_not_mem a (Or.inl ha)
          exact Or.inr ⟨_, ⟨a, ha, rfl⟩,
            ((CLKIDFormula.subst_atom _ _).trans
              (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))).symm⟩
    · ext φ
      simp only [Sequent.map_suc, hps, base', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have ⟨h1, h2⟩ := hbase_not_mem a (Or.inr ha)
        exact ⟨.atom (a.subst (renameXY x y n (n + 1))), ⟨_, ⟨a, ha, rfl⟩, rfl⟩,
          (CLKIDFormula.subst_atom _ _).trans (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        have ⟨h1, h2⟩ := hbase_not_mem a (Or.inr ha)
        exact ⟨_, ⟨a, ha, rfl⟩,
          ((CLKIDFormula.subst_atom _ _).trans
            (congrArg _ (subst_renameXY_swap hneq_xy a h1 h2))).symm⟩
  | eqR t =>
    rw [ruleInstance_eqR] at h
    rw [liftRule, clkidRuleInstance_eqR]
    exact ⟨h.1 ▸ rfl, by rw [Sequent.map_suc]; exact Set.mem_image_of_mem _ h.2⟩
  | indR P idx args =>
    rw [ruleInstance_indR] at h
    rw [liftRule, clkidRuleInstance_indR]
    rcases h with ⟨Δ', hsuc, hlen, hprems⟩
    refine ⟨CLKIDFormula.atom '' Δ', ?_, by simpa using hlen, ?_⟩
    · simp [hsuc, Set.image_insert_eq]
    · intro i
      have hi : i.1 < prems.length := by simpa using i.2
      rcases hprems ⟨i.1, hi⟩ with ⟨ha, hs⟩
      simp only [Fin.getElem_fin] at ha hs
      refine ⟨?_, ?_⟩
      · simp only [Fin.getElem_fin, List.getElem_map, Sequent.map_ant, ha]
      · simp only [Fin.getElem_fin, List.getElem_map, Sequent.map_suc, hs, Set.image_insert_eq]
  | caseRule P args fresh =>
    rw [ruleInstance_caseRule] at h
    rw [liftRule, clkidRuleInstance_caseRule]
    rcases h with ⟨Γ', hant, hlen, hprems⟩
    refine ⟨CLKIDFormula.atom '' Γ', ?_, by simpa using hlen, ?_⟩
    · simp [hant, Set.image_insert_eq]
    · intro idx
      rcases hprems idx with ⟨hinj, hfr, ha, hs⟩
      refine ⟨hinj, ?_, ?_, ?_⟩
      · intro k
        rw [CLKIDFormula.seqFreeVars_map_atom]
        exact hfr k
      · simp [ha, Set.image_union]
      · simp [hs]

private theorem liftTraceStep {S : InductiveSignature} {Φ : IndDefSet S}
    {seq : Sequent (BaseFormula S ℕ)} {r : RuleApp S Φ} {c : ℕ}
    {τ₀ τ₁ : BaseFormula S ℕ} (hmem : τ₀ ∈ seq.ant) (ht : TraceStep r c τ₀ τ₁) :
    CLKIDTraceStep (liftRule seq r) c (.atom τ₀) (.atom τ₁) := by
  cases r with
  | subst θ =>
    rw [traceStep_subst] at ht
    rw [liftRule, clkidTraceStep_subst, CLKIDFormula.subst_atom, ht]
  | eqLa x y t u =>
    rw [traceStep_eqLa] at ht
    rw [liftRule, clkidTraceStep_eqLeft]
    rcases ht with ⟨φ, h0, h1⟩
    set n := eqFreshBase seq x y t u
    have hgt : ∀ v ∈ ({x, y} : Set ℕ) ∪ seq.freeVars ∪ termVars t ∪ termVars u, v < n :=
      fun v hv ↦ lt_freshAbove (eqAvoid_finite seq x y t u) hv
    have hneq_xy : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
    have hnx : n ≠ x := Nat.ne_of_gt (hgt x (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
    have hny : n ≠ y := Nat.ne_of_gt (hgt y (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    have hn1x : n + 1 ≠ x := Nat.ne_of_gt (Nat.lt_succ_of_lt
      (hgt x (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
    have hn1y : n + 1 ≠ y := Nat.ne_of_gt (Nat.lt_succ_of_lt
      (hgt y (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    have hn_not : n ∉ φ.freeVars := by
      intro hfn
      have hτ : n ∈ τ₀.freeVars := by
        rw [h0, mem_freeVars_subst]
        exact ⟨n, hfn, by simp [hnx, hny]⟩
      have hseq : n ∈ seq.freeVars := (Sequent.mem_freeVars).mpr (Or.inl ⟨τ₀, hmem, hτ⟩)
      exact Nat.lt_irrefl n (hgt n (Or.inl (Or.inl (Or.inr hseq))))
    have hn1_not : n + 1 ∉ φ.freeVars := by
      intro hfn
      have hτ : n + 1 ∈ τ₀.freeVars := by
        rw [h0, mem_freeVars_subst]
        exact ⟨n + 1, hfn, by simp [hn1x, hn1y]⟩
      have hseq : n + 1 ∈ seq.freeVars := (Sequent.mem_freeVars).mpr (Or.inl ⟨τ₀, hmem, hτ⟩)
      have hlt := hgt (n + 1) (Or.inl (Or.inl (Or.inr hseq)))
      omega
    refine ⟨.atom (φ.subst (renameXY x y n (n + 1))), ?_, ?_⟩
    · rw [CLKIDFormula.subst_atom, subst_renameXY_swap hneq_xy φ hn_not hn1_not, h0]
    · rw [CLKIDFormula.subst_atom, subst_renameXY_swap hneq_xy φ hn_not hn1_not, h1]
  | caseRule P args fresh =>
    rw [traceStep_caseRule] at ht
    rw [liftRule, clkidTraceStep_caseRule]
    rcases ht with hprog | rfl
    · rw [isProgressStep_caseRule] at hprog
      rcases hprog with ⟨h0, hc, hd⟩
      exact Or.inl ((clkidIsProgressStep_caseRule P args fresh c _ _).mpr
        ⟨congrArg _ h0, hc, τ₁, hd, rfl⟩)
    · exact Or.inr rfl
  | axiomRule =>
    rw [traceStep_axiomRule] at ht
    rw [liftRule, clkidTraceStep_axiomRule]
    exact congrArg _ ht
  | weak =>
    rw [traceStep_weak] at ht
    rw [liftRule, clkidTraceStep_weak]
    exact congrArg _ ht
  | cut _ =>
    rw [traceStep_cut] at ht
    rw [liftRule, clkidTraceStep_cut]
    exact congrArg _ ht
  | eqR _ =>
    rw [traceStep_eqR] at ht
    rw [liftRule, clkidTraceStep_eqR]
    exact congrArg _ ht
  | indR _ _ _ =>
    rw [traceStep_indR] at ht
    rw [liftRule, clkidTraceStep_indR]
    exact congrArg _ ht

private noncomputable def liftDerivationTree {S : InductiveSignature} {Φ : IndDefSet S}
    (D : DerivationTree S Φ) : CLKIDDerivationTree .eqL S Φ where
  tree σ := (D.tree σ).map fun p ↦ (p.1.map CLKIDFormula.atom, liftNodeRule p.1 p.2)
  root_mem := by simpa using D.root_mem
  prefix_closed σ₁ σ₂ h := by
    simp only [Option.isSome_map] at h ⊢
    exact D.prefix_closed σ₁ σ₂ h
  child_closed σ n m hmn h := by
    simp only [Option.isSome_map] at h ⊢
    exact D.child_closed σ n m hmn h
  bud_no_child σ seq h := by
    cases ht : D.tree σ with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨s, lbl⟩
      cases lbl with
      | bud => simp [D.bud_no_child σ s ht]
      | rule r => simp [ht, liftNodeRule] at h
  rule_valid σ seq r h := by
    cases ht : D.tree σ with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨s, lbl⟩
      cases lbl with
      | bud => simp [ht, liftNodeRule] at h
      | rule r₀ =>
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq, liftNodeRule,
          CLKIDNodeRule.rule.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases D.rule_valid σ s r₀ ht with ⟨prems, hprems, hnone, hinst⟩
        refine ⟨prems.map (Sequent.map CLKIDFormula.atom), ?_, ?_, liftRule_valid hinst⟩
        · intro i
          have hi : i.1 < prems.length := by simpa using i.2
          rcases hprems ⟨i.1, hi⟩ with ⟨lbl', ht'⟩
          exact ⟨liftNodeRule prems[i.1] lbl', by simp [ht']⟩
        · simp [hnone]

/-- Every `Cℬ^ω` proof lifts to a `CLKID` proof of the corresponding atomic sequent. -/
theorem cbaseom_to_clkid {S : InductiveSignature} {Φ : IndDefSet S}
    {seq : Sequent (BaseFormula S ℕ)} (h : ProvableCBaseOm S Φ seq) :
    ProvableCLKID S Φ (seq.map CLKIDFormula.atom) := by
  rcases (provableCBaseOm_def S Φ seq).mp h with ⟨P, hroot⟩
  let D' : CLKIDDerivationTree .eqL S Φ := liftDerivationTree P.D
  have hD'_tree : ∀ σ, D'.tree σ =
      (P.D.tree σ).map fun p ↦ (p.1.map CLKIDFormula.atom, liftNodeRule p.1 p.2) :=
    fun _ ↦ rfl
  have hdom_eq : D'.dom = P.D.dom := by
    ext σ
    simp [CLKIDDerivationTree.mem_dom, DerivationTree.mem_dom, hD'_tree]
  have hbuds_eq : D'.buds = P.D.buds := by
    ext σ
    simp only [CLKIDDerivationTree.mem_buds, DerivationTree.mem_buds, hD'_tree]
    constructor
    · rintro ⟨s', ht⟩
      cases h0 : P.D.tree σ with
      | none => simp [h0] at ht
      | some p =>
        rcases p with ⟨s, lbl⟩
        cases lbl with
        | bud => exact ⟨s, rfl⟩
        | rule _ => simp [h0, liftNodeRule] at ht
    · rintro ⟨s, h0⟩
      exact ⟨s.map .atom, by simp [h0, liftNodeRule]⟩
  have hinner_eq : D'.innerNodes = P.D.innerNodes := by
    rw [D'.innerNodes_eq_dom_diff_buds, P.D.innerNodes_eq_dom_diff_buds, hdom_eq, hbuds_eq]
  have hseqOf : ∀ {σ} (h' : σ ∈ D'.dom) (h0 : σ ∈ P.D.dom),
      D'.seqOf h' = (P.D.seqOf h0).map CLKIDFormula.atom := by
    intro σ h' h0
    have ht0 := P.D.tree_eq_some_seqOf_ruleOf h0
    have ht' : D'.tree σ = some ((P.D.seqOf h0).map CLKIDFormula.atom,
        liftNodeRule (P.D.seqOf h0) (P.D.ruleOf h0)) := by
      rw [hD'_tree, ht0]
      rfl
    exact D'.seqOf_eq_of_tree_eq ht'
  let P' : CLKIDPreProof .eqL S Φ :=
    { D := D'
      dom_finite := hdom_eq ▸ P.dom_finite
      companion := fun σ hσ ↦ P.companion σ (hbuds_eq ▸ hσ)
      companion_inner := fun σ hσ ↦ hinner_eq ▸ P.companion_inner σ (hbuds_eq ▸ hσ)
      companion_seq := fun σ hσ ↦ by
        rw [hseqOf _ (P.D.innerNodes_subset_dom (P.companion_inner σ (hbuds_eq ▸ hσ))),
          hseqOf _ (P.D.buds_subset_dom (hbuds_eq ▸ hσ)), P.companion_seq] }
  have hunfoldStep_eq : ∀ cur n, P'.unfoldStep cur n = P.unfoldStep cur n := by
    intro cur n
    by_cases hb : cur ++ [n] ∈ P.D.buds
    · have hb' : cur ++ [n] ∈ P'.D.buds := hbuds_eq ▸ hb
      rw [P'.unfoldStep_of_mem_buds hb', P.unfoldStep_of_mem_buds hb]
    · have hb' : cur ++ [n] ∉ P'.D.buds := fun h1 ↦ hb (hbuds_eq ▸ h1)
      by_cases hd : cur ++ [n] ∈ P.D.dom
      · have hd' : cur ++ [n] ∈ P'.D.dom := hdom_eq ▸ hd
        rw [P'.unfoldStep_of_not_mem_buds_of_mem_dom hb' hd',
          P.unfoldStep_of_not_mem_buds_of_mem_dom hb hd]
      · have hd' : cur ++ [n] ∉ P'.D.dom := fun h1 ↦ hd (hdom_eq ▸ h1)
        rw [P'.unfoldStep_of_not_mem_dom hd', P.unfoldStep_of_not_mem_dom hd]
  have hunfoldNode_eq : ∀ σ, P'.unfoldNode σ = P.unfoldNode σ := by
    have hfrom : ∀ σ start, P'.unfoldNodeFrom start σ = P.unfoldNodeFrom start σ := by
      intro σ
      induction σ with
      | nil =>
        intro start
        rw [CLKIDPreProof.unfoldNodeFrom_nil, CBaseOmPreProof.unfoldNodeFrom_nil]
      | cons n ns ih =>
        intro start
        simp only [CLKIDPreProof.unfoldNodeFrom_cons, CBaseOmPreProof.unfoldNodeFrom_cons,
          hunfoldStep_eq]
        cases P.unfoldStep start n <;> simp [ih]
    intro σ
    rw [← List.nil_append σ, P'.unfoldNode_append, P.unfoldNode_append,
      P'.unfoldNode_eq_self_of_inner P'.root_inner,
      P.unfoldNode_eq_self_of_inner P.root_inner, Option.bind_some, Option.bind_some]
    exact hfrom σ []
  have htreeUnf : ∀ σ, P'.treeUnfolding.tree σ =
      (P.treeUnfolding.tree σ).map fun p ↦ (p.1.map .atom, liftNodeRule p.1 p.2) := by
    intro σ
    rw [P'.treeUnfolding_tree, P.treeUnfolding_tree, hunfoldNode_eq]
    cases P.unfoldNode σ <;> rfl
  have hgtc : CLKIDSatisfiesGTC P'.treeUnfolding := by
    rw [clkidSatisfiesGTC_def]
    intro π'
    let π : InfPath P.treeUnfolding :=
      { nodes := π'.nodes
        mem := fun i ↦ by
          have hm := (P'.treeUnfolding.mem_dom).mp (π'.mem i)
          rw [htreeUnf, Option.isSome_map] at hm
          exact (P.treeUnfolding.mem_dom).mpr hm
        step := π'.step }
    rcases (satisfiesGTC_def _).mp P.gtc π with ⟨p, τ, hprog⟩
    rcases (isInfProgressing_def _ _ _).mp hprog with ⟨htrace, hinf⟩
    rcases (isInfTrace_def _ _ _).mp htrace with ⟨hmem, hstep⟩
    refine ⟨p, fun k ↦ .atom (τ k), (clkidIsInfProgressing_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine (clkidIsInfTrace_def _ _ _).mpr ⟨?_, ?_⟩
      · intro k
        have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
        have ht' : P'.treeUnfolding.tree (π'.nodes (p + k)) =
            some ((P.treeUnfolding.seqOf (π.mem (p + k))).map .atom,
              liftNodeRule (P.treeUnfolding.seqOf (π.mem (p + k)))
                (P.treeUnfolding.ruleOf (π.mem (p + k)))) := by
          rw [htreeUnf, ht0]
          rfl
        rw [P'.treeUnfolding.seqOf_eq_of_tree_eq ht', Sequent.map_ant, CLKIDFormula.isIndPred_atom]
        exact ⟨Set.mem_image_of_mem _ (hmem k).1, (hmem k).2⟩
      · intro k
        rcases hstep k with ⟨r, c, hrule, hnext, hts⟩
        have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
        rw [hrule] at ht0
        have ht' : P'.treeUnfolding.tree (π'.nodes (p + k)) =
            some ((P.treeUnfolding.seqOf (π.mem (p + k))).map .atom,
              .rule (liftRule (P.treeUnfolding.seqOf (π.mem (p + k))) r)) := by
          rw [htreeUnf, ht0]
          rfl
        exact ⟨liftRule _ r, c, P'.treeUnfolding.ruleOf_eq_of_tree_eq ht', hnext,
          liftTraceStep (hmem k).1 hts⟩
    · intro N
      rcases hinf N with ⟨k, hk, hpp⟩
      rcases (isProgressPoint_def _ _ _ _).mp hpp with ⟨r, c, hrule, hnext, hps⟩
      have ht0 := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
      rw [hrule] at ht0
      have ht' : P'.treeUnfolding.tree (π'.nodes (p + k)) =
          some ((P.treeUnfolding.seqOf (π.mem (p + k))).map .atom,
            .rule (liftRule (P.treeUnfolding.seqOf (π.mem (p + k))) r)) := by
        rw [htreeUnf, ht0]
        rfl
      refine ⟨k, hk, (clkidIsProgressPoint_def _ _ _ _).mpr ⟨liftRule _ r, c,
        P'.treeUnfolding.ruleOf_eq_of_tree_eq ht', hnext, ?_⟩⟩
      cases r with
      | caseRule P₀ args fresh =>
        rw [isProgressStep_caseRule] at hps
        rcases hps with ⟨h0, hc, hd⟩
        rw [liftRule, clkidIsProgressStep_caseRule]
        exact ⟨congrArg _ h0, hc, τ (k + 1), hd, rfl⟩
      | _ => simp at hps
  refine (provableCLKID_def _ _ _).mpr ⟨⟨P', hgtc⟩, ?_⟩
  have hroot_dom : [] ∈ P.D.dom := (P.D.mem_dom).mpr P.D.root_mem
  have hroot_dom' : [] ∈ D'.dom := (D'.mem_dom).mpr D'.root_mem
  rw [← D'.seqOf_nil hroot_dom', hseqOf hroot_dom' hroot_dom, P.D.seqOf_nil, hroot]

/-- `TeF(s) ⊢ FsT(e)` is provable in `CLKID`. -/
theorem provable_clkid_tef_s_fst_e :
    ProvableCLKID counterexSig counterexIndDefs clkidRootSequent :=
  cbaseom_to_clkid provable_tef_s_fst_e

/-! ### Collapse of Cut-Free Atomic `CLKID^ω_a` and `CLKID` Proofs to `Cℬ^ω` -/

private def IsAtomicSeq {S : InductiveSignature} (s : Sequent (CLKIDFormula S)) : Prop :=
  (∀ φ ∈ s.ant, ∃ a, φ = .atom a) ∧ (∀ φ ∈ s.suc, ∃ a, φ = .atom a)

private def projSeq {S : InductiveSignature} (s : Sequent (CLKIDFormula S)) :
    Sequent (BaseFormula S ℕ) where
  ant := CLKIDFormula.atom ⁻¹' s.ant
  suc := CLKIDFormula.atom ⁻¹' s.suc
  ant_finite := s.ant_finite.preimage (Set.injOn_of_injective fun _ _ h ↦ CLKIDFormula.atom.inj h)
  suc_finite := s.suc_finite.preimage (Set.injOn_of_injective fun _ _ h ↦ CLKIDFormula.atom.inj h)

private theorem projSeq_map_atom {S : InductiveSignature} (s : Sequent (BaseFormula S ℕ)) :
    projSeq (s.map CLKIDFormula.atom) = s := by
  ext a <;> simp [projSeq]

private theorem map_atom_projSeq {S : InductiveSignature} {s : Sequent (CLKIDFormula S)}
    (h : IsAtomicSeq s) : (projSeq s).map CLKIDFormula.atom = s := by
  ext φ
  · simp only [Sequent.map_ant, projSeq, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha,
      fun hφ ↦ by rcases h.1 φ hφ with ⟨a, rfl⟩; exact ⟨a, hφ, rfl⟩⟩
  · simp only [Sequent.map_suc, projSeq, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha,
      fun hφ ↦ by rcases h.2 φ hφ with ⟨a, rfl⟩; exact ⟨a, hφ, rfl⟩⟩

private def projRule {S : InductiveSignature} {Φ : IndDefSet S} :
    CLKIDRuleApp S Φ → RuleApp S Φ
  | .axiomRule => .axiomRule
  | .weak => .weak
  | .subst θ => .subst θ
  | .eqLeft x y t u => .eqLa x y t u
  | .eqR t => .eqR t
  | .indR P idx args => .indR P idx args
  | .caseRule P args fresh => .caseRule P args fresh
  | _ => .axiomRule

private def projNodeRule {S : InductiveSignature} {Φ : IndDefSet S} :
    CLKIDNodeRule S Φ → NodeRule S Φ
  | .bud => .bud
  | .rule r => .rule (projRule r)

private theorem projRule_not_isCut {S : InductiveSignature} {Φ : IndDefSet S}
    (r : CLKIDRuleApp S Φ) : ¬(projRule r).isCut := by
  cases r <;> simp [projRule]

private theorem atomic_rule_project {S : InductiveSignature} {Φ : IndDefSet S}
    {r : CLKIDRuleApp S Φ} {prems : List (Sequent (CLKIDFormula S))}
    {concl : Sequent (CLKIDFormula S)} (hncut : ¬r.isCut) (hat : IsAtomicSeq concl)
    (hinst : CLKIDRuleInstance .eqLa S Φ r prems concl) :
    (∀ prem ∈ prems, IsAtomicSeq prem) ∧
    RuleInstance S Φ (projRule r) (prems.map projSeq) (projSeq concl) := by
  cases r with
  | axiomRule =>
    rw [clkidRuleInstance_axiom] at hinst
    rcases hinst with ⟨rfl, ⟨φ, h1, h2⟩⟩
    rcases hat.1 φ h1 with ⟨a, rfl⟩
    exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h),
      ruleInstance_axiom.mpr ⟨rfl, ⟨a, h1, h2⟩⟩⟩
  | weak =>
    rw [clkidRuleInstance_weak] at hinst
    rcases hinst with ⟨prem, rfl, ha, hs⟩
    refine ⟨?_, ruleInstance_weak.mpr ⟨projSeq prem, rfl, fun a h ↦ ha h, fun a h ↦ hs h⟩⟩
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨fun φ hφ ↦ hat.1 φ (ha hφ), fun φ hφ ↦ hat.2 φ (hs hφ)⟩
  | cut φ => exact (hncut (CLKIDRuleApp.isCut_cut φ)).elim
  | subst θ =>
    rw [clkidRuleInstance_subst] at hinst
    rcases hinst with ⟨prem, rfl, rfl⟩
    have hprem_at : IsAtomicSeq prem := by
      refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
      · have hmem : φ.subst θ ∈ (CLKIDFormula.seqSubst θ prem).ant := by
          rw [CLKIDFormula.seqSubst_ant]
          exact Set.mem_image_of_mem _ hφ
        rcases hat.1 (φ.subst θ) hmem with ⟨a, ha⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom ha with ⟨a', rfl, _⟩
        exact ⟨a', rfl⟩
      · have hmem : φ.subst θ ∈ (CLKIDFormula.seqSubst θ prem).suc := by
          rw [CLKIDFormula.seqSubst_suc]
          exact Set.mem_image_of_mem _ hφ
        rcases hat.2 (φ.subst θ) hmem with ⟨a, ha⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom ha with ⟨a', rfl, _⟩
        exact ⟨a', rfl⟩
    refine ⟨by simpa using hprem_at, ruleInstance_subst.mpr ⟨projSeq prem, rfl, ?_⟩⟩
    ext a
    · simp only [projSeq, Sequent.subst_ant, Set.mem_preimage, CLKIDFormula.seqSubst_ant,
        Set.mem_image]
      constructor
      · rintro ⟨φ, hφ, hsub⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom hsub with ⟨a', rfl, ha'⟩
        exact ⟨a', hφ, ha'⟩
      · rintro ⟨a', ha', rfl⟩
        exact ⟨.atom a', ha', CLKIDFormula.subst_atom θ a'⟩
    · simp only [projSeq, Sequent.subst_suc, Set.mem_preimage, CLKIDFormula.seqSubst_suc,
        Set.mem_image]
      constructor
      · rintro ⟨φ, hφ, hsub⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom hsub with ⟨a', rfl, ha'⟩
        exact ⟨a', hφ, ha'⟩
      · rintro ⟨a', ha', rfl⟩
        exact ⟨.atom a', ha', CLKIDFormula.subst_atom θ a'⟩
  | eqLeft x y t u =>
    rw [clkidRuleInstance_eqLeft_eqLa] at hinst
    rcases hinst with ⟨prem, rfl, base, hca, hcs, hpa, hps⟩
    have hbase_at : IsAtomicSeq base := by
      refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
      · rcases hat.1 _ (hca.symm ▸ Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hφ))
          with ⟨a, ha⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom ha with ⟨a', rfl, _⟩
        exact ⟨a', rfl⟩
      · rcases hat.2 _ (hcs.symm ▸ Set.mem_image_of_mem _ hφ) with ⟨a, ha⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom ha with ⟨a', rfl, _⟩
        exact ⟨a', rfl⟩
    have hprem_at : IsAtomicSeq prem := by
      refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
      · rw [hpa] at hφ
        rcases hφ with rfl | ⟨ψ, hψ, rfl⟩
        · exact ⟨.eq t u, rfl⟩
        · rcases hbase_at.1 ψ hψ with ⟨a, rfl⟩
          exact ⟨a.subst _, CLKIDFormula.subst_atom _ a⟩
      · rw [hps] at hφ
        rcases hφ with ⟨ψ, hψ, rfl⟩
        rcases hbase_at.2 ψ hψ with ⟨a, rfl⟩
        exact ⟨a.subst _, CLKIDFormula.subst_atom _ a⟩
    refine ⟨by simpa using hprem_at,
      ruleInstance_eqLa.mpr ⟨projSeq prem, rfl, projSeq base, ?_, ?_, ?_, ?_⟩⟩
    · ext a
      simp only [projSeq, Set.mem_preimage, hca, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (h | ⟨ψ, hψ, hsub⟩)
        · exact Or.inl (CLKIDFormula.atom.inj h)
        · rcases CLKIDFormula.eq_atom_of_subst_eq_atom hsub with ⟨a', rfl, ha'⟩
          exact Or.inr ⟨a', hψ, ha'⟩
      · rintro (rfl | ⟨a', ha', rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨.atom a', ha', CLKIDFormula.subst_atom _ a'⟩
    · ext a
      simp only [projSeq, Set.mem_preimage, hcs, Set.mem_image]
      constructor
      · rintro ⟨ψ, hψ, hsub⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom hsub with ⟨a', rfl, ha'⟩
        exact ⟨a', hψ, ha'⟩
      · rintro ⟨a', ha', rfl⟩
        exact ⟨.atom a', ha', CLKIDFormula.subst_atom _ a'⟩
    · ext a
      simp only [projSeq, Set.mem_preimage, hpa, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (h | ⟨ψ, hψ, hsub⟩)
        · exact Or.inl (CLKIDFormula.atom.inj h)
        · rcases CLKIDFormula.eq_atom_of_subst_eq_atom hsub with ⟨a', rfl, ha'⟩
          exact Or.inr ⟨a', hψ, ha'⟩
      · rintro (rfl | ⟨a', ha', rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨.atom a', ha', CLKIDFormula.subst_atom _ a'⟩
    · ext a
      simp only [projSeq, Set.mem_preimage, hps, Set.mem_image]
      constructor
      · rintro ⟨ψ, hψ, hsub⟩
        rcases CLKIDFormula.eq_atom_of_subst_eq_atom hsub with ⟨a', rfl, ha'⟩
        exact ⟨a', hψ, ha'⟩
      · rintro ⟨a', ha', rfl⟩
        exact ⟨.atom a', ha', CLKIDFormula.subst_atom _ a'⟩
  | eqR t =>
    rw [clkidRuleInstance_eqR] at hinst
    rcases hinst with ⟨rfl, hmem⟩
    exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h), ruleInstance_eqR.mpr ⟨rfl, hmem⟩⟩
  | indR P idx args =>
    rw [clkidRuleInstance_indR] at hinst
    rcases hinst with ⟨Δ', hsuc, hlen, hprems⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      rcases hprems ⟨i, hi⟩ with ⟨ha, hs⟩
      simp only [Fin.getElem_fin] at ha hs
      refine ⟨fun φ hφ ↦ hat.1 φ (ha ▸ hφ), fun φ hφ ↦ ?_⟩
      rw [hs] at hφ
      rcases hφ with rfl | hφ
      · exact ⟨_, rfl⟩
      · exact hat.2 φ (hsuc.symm ▸ Set.mem_insert_of_mem _ hφ)
    · rw [projRule, ruleInstance_indR]
      refine ⟨CLKIDFormula.atom ⁻¹' Δ', ?_, by simpa using hlen, ?_⟩
      · ext a
        simp [projSeq, hsuc]
      · intro i
        have hi : i.1 < prems.length := by simpa using i.2
        rcases hprems ⟨i.1, hi⟩ with ⟨ha, hs⟩
        simp only [Fin.getElem_fin] at ha hs
        refine ⟨by simp only [Fin.getElem_fin, List.getElem_map, projSeq, ha], ?_⟩
        ext a
        simp only [Fin.getElem_fin, List.getElem_map, projSeq, Set.mem_preimage, hs,
          Set.mem_insert_iff, CLKIDFormula.atom.injEq]
  | caseRule P args fresh =>
    rw [clkidRuleInstance_caseRule] at hinst
    rcases hinst with ⟨Γ', hant, hlen, hprems⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      rcases hprems ⟨i, hlen ▸ hi⟩ with ⟨_, _, ha, hs⟩
      refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ hat.2 φ (hs ▸ hφ)⟩
      rw [ha] at hφ
      rcases hφ with ((h1 | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩
      · exact hat.1 φ (hant.symm ▸ Set.mem_insert_of_mem _ h1)
      · exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
    · rw [projRule, ruleInstance_caseRule]
      refine ⟨CLKIDFormula.atom ⁻¹' Γ', ?_, by simpa using hlen, ?_⟩
      · ext a
        simp [projSeq, hant]
      · intro idx
        rcases hprems idx with ⟨hinj, hfr, ha, hs⟩
        refine ⟨hinj, ?_, ?_, by simp [projSeq, hs]⟩
        · intro k
          rw [← CLKIDFormula.seqFreeVars_map_atom, map_atom_projSeq hat]
          exact hfr k
        · ext a
          simp [projSeq, ha]
  | negL φ =>
    rw [clkidRuleInstance_negL] at hinst
    rcases hinst with ⟨Γ', _, _, ha, _, _⟩
    rcases hat.1 (.neg φ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | negR φ =>
    rw [clkidRuleInstance_negR] at hinst
    rcases hinst with ⟨Δ', _, _, hs, _, _⟩
    rcases hat.2 (.neg φ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | andL φ ψ =>
    rw [clkidRuleInstance_andL] at hinst
    rcases hinst with ⟨Γ', _, _, ha, _, _⟩
    rcases hat.1 (.and φ ψ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | andR φ ψ =>
    rw [clkidRuleInstance_andR] at hinst
    rcases hinst with ⟨Δ', _, _, _, hs, _, _, _, _⟩
    rcases hat.2 (.and φ ψ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | orL φ ψ =>
    rw [clkidRuleInstance_orL] at hinst
    rcases hinst with ⟨Γ', _, _, _, ha, _, _, _, _⟩
    rcases hat.1 (.or φ ψ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | orR φ ψ =>
    rw [clkidRuleInstance_orR] at hinst
    rcases hinst with ⟨Δ', _, _, hs, _, _⟩
    rcases hat.2 (.or φ ψ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | impL φ ψ =>
    rw [clkidRuleInstance_impL] at hinst
    rcases hinst with ⟨Γ', _, _, _, ha, _, _, _, _⟩
    rcases hat.1 (.imp φ ψ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | impR φ ψ =>
    rw [clkidRuleInstance_impR] at hinst
    rcases hinst with ⟨Δ', _, _, hs, _, _⟩
    rcases hat.2 (.imp φ ψ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | allL x φ t =>
    rw [clkidRuleInstance_allL] at hinst
    rcases hinst with ⟨Γ', _, _, ha, _, _⟩
    rcases hat.1 (.all x φ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | allR x φ =>
    rw [clkidRuleInstance_allR] at hinst
    rcases hinst with ⟨Δ', _, _, hs, _, _, _, _⟩
    rcases hat.2 (.all x φ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | exL x φ =>
    rw [clkidRuleInstance_exL] at hinst
    rcases hinst with ⟨Γ', _, _, ha, _, _, _, _⟩
    rcases hat.1 (.ex x φ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | exR x φ t =>
    rw [clkidRuleInstance_exR] at hinst
    rcases hinst with ⟨Δ', _, _, hs, _, _⟩
    rcases hat.2 (.ex x φ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h

private theorem atomic_trace_project {S : InductiveSignature} {Φ : IndDefSet S}
    {r : CLKIDRuleApp S Φ} {prems : List (Sequent (CLKIDFormula S))}
    {concl : Sequent (CLKIDFormula S)} (hncut : ¬r.isCut) (hat : IsAtomicSeq concl)
    (hinst : CLKIDRuleInstance .eqLa S Φ r prems concl) {c : ℕ} {a₀ a₁ : BaseFormula S ℕ}
    (hts : CLKIDTraceStep r c (.atom a₀) (.atom a₁)) :
    TraceStep (projRule r) c a₀ a₁ := by
  cases r with
  | axiomRule =>
    rw [clkidTraceStep_axiomRule] at hts
    rw [projRule, traceStep_axiomRule]
    exact CLKIDFormula.atom.inj hts
  | weak =>
    rw [clkidTraceStep_weak] at hts
    rw [projRule, traceStep_weak]
    exact CLKIDFormula.atom.inj hts
  | cut φ => exact (hncut (CLKIDRuleApp.isCut_cut φ)).elim
  | subst θ =>
    rw [clkidTraceStep_subst, CLKIDFormula.subst_atom] at hts
    rw [projRule, traceStep_subst]
    exact CLKIDFormula.atom.inj hts
  | eqLeft x y t u =>
    rw [clkidTraceStep_eqLeft] at hts
    rw [projRule, traceStep_eqLa]
    rcases hts with ⟨φ, h0, h1⟩
    rcases CLKIDFormula.eq_atom_of_subst_eq_atom h0.symm with ⟨a, rfl, ha0⟩
    rw [CLKIDFormula.subst_atom] at h1
    exact ⟨a, ha0.symm, CLKIDFormula.atom.inj h1⟩
  | eqR _ =>
    rw [clkidTraceStep_eqR] at hts
    rw [projRule, traceStep_eqR]
    exact CLKIDFormula.atom.inj hts
  | indR _ _ _ =>
    rw [clkidTraceStep_indR] at hts
    rw [projRule, traceStep_indR]
    exact CLKIDFormula.atom.inj hts
  | caseRule P args fresh =>
    rw [clkidTraceStep_caseRule] at hts
    rw [projRule, traceStep_caseRule]
    rcases hts with hprog | heq
    · rw [clkidIsProgressStep_caseRule] at hprog
      rcases hprog with ⟨h0, hc, a', hd, ha'⟩
      exact Or.inl ((isProgressStep_caseRule P args fresh c a₀ a₁).mpr
        ⟨CLKIDFormula.atom.inj h0, hc, CLKIDFormula.atom.inj ha' ▸ hd⟩)
    · exact Or.inr (CLKIDFormula.atom.inj heq)
  | negL φ =>
    rw [clkidRuleInstance_negL] at hinst
    rcases hinst with ⟨_, _, _, ha, _, _⟩
    rcases hat.1 (.neg φ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | negR φ =>
    rw [clkidRuleInstance_negR] at hinst
    rcases hinst with ⟨_, _, _, hs, _, _⟩
    rcases hat.2 (.neg φ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | andL φ ψ =>
    rw [clkidRuleInstance_andL] at hinst
    rcases hinst with ⟨_, _, _, ha, _, _⟩
    rcases hat.1 (.and φ ψ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | andR φ ψ =>
    rw [clkidRuleInstance_andR] at hinst
    rcases hinst with ⟨_, _, _, _, hs, _, _, _, _⟩
    rcases hat.2 (.and φ ψ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | orL φ ψ =>
    rw [clkidRuleInstance_orL] at hinst
    rcases hinst with ⟨_, _, _, _, ha, _, _, _, _⟩
    rcases hat.1 (.or φ ψ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | orR φ ψ =>
    rw [clkidRuleInstance_orR] at hinst
    rcases hinst with ⟨_, _, _, hs, _, _⟩
    rcases hat.2 (.or φ ψ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | impL φ ψ =>
    rw [clkidRuleInstance_impL] at hinst
    rcases hinst with ⟨_, _, _, _, ha, _, _, _, _⟩
    rcases hat.1 (.imp φ ψ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | impR φ ψ =>
    rw [clkidRuleInstance_impR] at hinst
    rcases hinst with ⟨_, _, _, hs, _, _⟩
    rcases hat.2 (.imp φ ψ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | allL x φ _ =>
    rw [clkidRuleInstance_allL] at hinst
    rcases hinst with ⟨_, _, _, ha, _, _⟩
    rcases hat.1 (.all x φ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | allR x φ =>
    rw [clkidRuleInstance_allR] at hinst
    rcases hinst with ⟨_, _, _, hs, _, _, _, _⟩
    rcases hat.2 (.all x φ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | exL x φ =>
    rw [clkidRuleInstance_exL] at hinst
    rcases hinst with ⟨_, _, _, ha, _, _, _, _⟩
    rcases hat.1 (.ex x φ) (ha.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h
  | exR x φ _ =>
    rw [clkidRuleInstance_exR] at hinst
    rcases hinst with ⟨_, _, _, hs, _, _⟩
    rcases hat.2 (.ex x φ) (hs.symm ▸ Set.mem_insert _ _) with ⟨_, h⟩
    cases h

/-- Any cut-free `CLKID^ω_a` proof of an atomic sequent `seq.map atom` projects directly to a
cut-free `Cℬ^ω` proof of `seq`. -/
theorem clkida_cutFree_to_cbaseom_cutFree {S : InductiveSignature} {Φ : IndDefSet S}
    {seq : Sequent (BaseFormula S ℕ)}
    (h : CutFreeProvableCLKIDa S Φ (seq.map CLKIDFormula.atom)) :
    CutFreeProvableCBaseOm S Φ seq := by
  rcases (cutFreeProvableCLKIDa_def S Φ _).mp h with ⟨P, hroot, hcf⟩
  -- Every node in `P.D` carries a purely atomic sequent
  have hall_atomic : ∀ σ (hσ : σ ∈ P.D.dom), IsAtomicSeq (P.D.seqOf hσ) := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil =>
      intro h0
      rw [P.D.seqOf_nil h0, hroot]
      exact ⟨fun φ hφ ↦ by
        rw [Sequent.map_ant] at hφ
        rcases hφ with ⟨a, _, ha⟩
        exact ⟨a, ha.symm⟩,
        fun φ hφ ↦ by
        rw [Sequent.map_suc] at hφ
        rcases hφ with ⟨a, _, ha⟩
        exact ⟨a, ha.symm⟩⟩
    | append_singleton τ c ih =>
      intro hτc
      have hτ_dom : τ ∈ P.D.dom :=
        (P.D.mem_dom).mpr (P.D.prefix_closed τ [c] ((P.D.mem_dom).mp hτc))
      have hτ_nbud : τ ∉ P.D.buds := fun hbud ↦
        P.D.bud_not_strict_prefix_dom hbud (List.cons_ne_nil c []) hτc
      have hτ_in : τ ∈ P.D.innerNodes := by
        rw [P.D.innerNodes_eq_dom_diff_buds]
        exact ⟨hτ_dom, hτ_nbud⟩
      rcases (P.D.mem_innerNodes).mp hτ_in with ⟨sτ, r, htτ⟩
      have hsτ_at : IsAtomicSeq sτ := by
        rw [← P.D.seqOf_eq_of_tree_eq (h := hτ_dom) htτ]
        exact ih hτ_dom
      rcases P.D.rule_valid τ sτ r htτ with ⟨prems, hprems, hnone, hinst⟩
      have hc_lt : c < prems.length := by
        by_contra hge
        have hge' : prems.length ≤ c := Nat.le_of_not_lt hge
        have hsome := P.D.child_closed τ c prems.length hge' ((P.D.mem_dom).mp hτc)
        rw [hnone] at hsome
        simp at hsome
      rcases hprems ⟨c, hc_lt⟩ with ⟨lbl, htc⟩
      rw [P.D.seqOf_eq_of_tree_eq htc]
      exact (atomic_rule_project (P.D.isCutFree_def.mp hcf τ sτ r htτ) hsτ_at hinst).1
        prems[c] (List.getElem_mem hc_lt)
  let D₀ : DerivationTree S Φ :=
    { tree := fun σ ↦ (P.D.tree σ).map fun p ↦ (projSeq p.1, projNodeRule p.2)
      root_mem := by simpa using P.D.root_mem
      prefix_closed := fun σ₁ σ₂ h ↦ by
        simp only [Option.isSome_map] at h ⊢
        exact P.D.prefix_closed σ₁ σ₂ h
      child_closed := fun σ n m hmn h ↦ by
        simp only [Option.isSome_map] at h ⊢
        exact P.D.child_closed σ n m hmn h
      bud_no_child := fun σ s h ↦ by
        cases ht : P.D.tree σ with
        | none => simp [ht] at h
        | some p =>
          rcases p with ⟨s', lbl⟩
          cases lbl with
          | bud => simp [P.D.bud_no_child σ s' ht]
          | rule _ => simp [ht, projNodeRule] at h
      rule_valid := fun σ s r h ↦ by
        cases ht : P.D.tree σ with
        | none => simp [ht] at h
        | some p =>
          rcases p with ⟨s', lbl⟩
          cases lbl with
          | bud => simp [ht, projNodeRule] at h
          | rule r' =>
            simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq, projNodeRule,
              NodeRule.rule.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hσ_dom : σ ∈ P.D.dom := (P.D.mem_dom).mpr (by simp [ht])
            have hs'_at : IsAtomicSeq s' := by
              rw [← P.D.seqOf_eq_of_tree_eq (h := hσ_dom) ht]
              exact hall_atomic σ hσ_dom
            rcases P.D.rule_valid σ s' r' ht with ⟨prems, hprems, hnone, hinst⟩
            refine ⟨prems.map projSeq, ?_, by simp [hnone],
              (atomic_rule_project (P.D.isCutFree_def.mp hcf σ s' r' ht) hs'_at hinst).2⟩
            intro i
            have hi : i.1 < prems.length := by simpa using i.2
            rcases hprems ⟨i.1, hi⟩ with ⟨lbl', hi'⟩
            exact ⟨projNodeRule lbl', by simp [hi']⟩ }
  have hD₀_tree : ∀ σ, D₀.tree σ =
      (P.D.tree σ).map fun p ↦ (projSeq p.1, projNodeRule p.2) :=
    fun _ ↦ rfl
  have hdom_eq : D₀.dom = P.D.dom := by
    ext σ
    simp [DerivationTree.mem_dom, CLKIDDerivationTree.mem_dom, hD₀_tree]
  have hbuds_eq : D₀.buds = P.D.buds := by
    ext σ
    simp only [DerivationTree.mem_buds, CLKIDDerivationTree.mem_buds, hD₀_tree]
    constructor
    · rintro ⟨s, h⟩
      cases ht : P.D.tree σ with
      | none => simp [ht] at h
      | some p =>
        rcases p with ⟨s', lbl⟩
        cases lbl with
        | bud => exact ⟨s', rfl⟩
        | rule _ => simp [ht, projNodeRule] at h
    · rintro ⟨s', ht⟩
      exact ⟨projSeq s', by simp [ht, projNodeRule]⟩
  have hinner_eq : D₀.innerNodes = P.D.innerNodes := by
    rw [D₀.innerNodes_eq_dom_diff_buds, P.D.innerNodes_eq_dom_diff_buds, hdom_eq, hbuds_eq]
  have hseqOf : ∀ {σ} (h0 : σ ∈ D₀.dom) (h' : σ ∈ P.D.dom),
      D₀.seqOf h0 = projSeq (P.D.seqOf h') := by
    intro σ h0 h'
    have ht := P.D.tree_eq_some_seqOf_ruleOf h'
    have ht0 : D₀.tree σ = some (projSeq (P.D.seqOf h'), projNodeRule (P.D.ruleOf h')) := by
      rw [hD₀_tree, ht]
      rfl
    exact D₀.seqOf_eq_of_tree_eq ht0
  let P₀ : CBaseOmPreProof S Φ :=
    { D := D₀
      dom_finite := hdom_eq ▸ P.dom_finite
      companion := fun σ hσ ↦ P.companion σ (hbuds_eq ▸ hσ)
      companion_inner := fun σ hσ ↦ hinner_eq ▸ P.companion_inner σ (hbuds_eq ▸ hσ)
      companion_seq := fun σ hσ ↦ by
        rw [hseqOf _ (P.D.innerNodes_subset_dom (P.companion_inner σ (hbuds_eq ▸ hσ))),
          hseqOf _ (P.D.buds_subset_dom (hbuds_eq ▸ hσ)), P.companion_seq] }
  have hunfoldStep_eq : ∀ cur n, P₀.unfoldStep cur n = P.unfoldStep cur n := by
    intro cur n
    by_cases hb : cur ++ [n] ∈ P.D.buds
    · have hb₀ : cur ++ [n] ∈ P₀.D.buds := hbuds_eq ▸ hb
      rw [P₀.unfoldStep_of_mem_buds hb₀, P.unfoldStep_of_mem_buds hb]
    · have hb₀ : cur ++ [n] ∉ P₀.D.buds := fun h1 ↦ hb (hbuds_eq ▸ h1)
      by_cases hd : cur ++ [n] ∈ P.D.dom
      · have hd₀ : cur ++ [n] ∈ P₀.D.dom := hdom_eq ▸ hd
        rw [P₀.unfoldStep_of_not_mem_buds_of_mem_dom hb₀ hd₀,
          P.unfoldStep_of_not_mem_buds_of_mem_dom hb hd]
      · have hd₀ : cur ++ [n] ∉ P₀.D.dom := fun h1 ↦ hd (hdom_eq ▸ h1)
        rw [P₀.unfoldStep_of_not_mem_dom hd₀, P.unfoldStep_of_not_mem_dom hd]
  have hunfoldNode_eq : ∀ σ, P₀.unfoldNode σ = P.unfoldNode σ := by
    have hfrom : ∀ σ start, P₀.unfoldNodeFrom start σ = P.unfoldNodeFrom start σ := by
      intro σ
      induction σ with
      | nil =>
        intro start
        rw [CBaseOmPreProof.unfoldNodeFrom_nil, CLKIDPreProof.unfoldNodeFrom_nil]
      | cons n ns ih =>
        intro start
        simp only [CBaseOmPreProof.unfoldNodeFrom_cons, CLKIDPreProof.unfoldNodeFrom_cons,
          hunfoldStep_eq]
        cases P.unfoldStep start n <;> simp [ih]
    intro σ
    rw [← List.nil_append σ, P₀.unfoldNode_append, P.unfoldNode_append,
      P₀.unfoldNode_eq_self_of_inner P₀.root_inner,
      P.unfoldNode_eq_self_of_inner P.root_inner, Option.bind_some, Option.bind_some]
    exact hfrom σ []
  have htreeUnf : ∀ σ, P₀.treeUnfolding.tree σ =
      (P.treeUnfolding.tree σ).map fun p ↦ (projSeq p.1, projNodeRule p.2) := by
    intro σ
    rw [P₀.treeUnfolding_tree, P.treeUnfolding_tree, hunfoldNode_eq]
    cases P.unfoldNode σ <;> rfl
  have hgtc : SatisfiesGTC P₀.treeUnfolding := by
    rw [satisfiesGTC_def]
    intro π₀
    let π : CLKIDInfPath P.treeUnfolding :=
      { nodes := π₀.nodes
        mem := fun i ↦ by
          have hm := (P₀.treeUnfolding.mem_dom).mp (π₀.mem i)
          rw [htreeUnf, Option.isSome_map] at hm
          exact (P.treeUnfolding.mem_dom).mpr hm
        step := π₀.step }
    rcases (clkidSatisfiesGTC_def _).mp P.gtc π with ⟨p, τ, hprog⟩
    rcases (clkidIsInfProgressing_def _ _ _).mp hprog with ⟨htrace, hinf⟩
    rcases (clkidIsInfTrace_def _ _ _).mp htrace with ⟨hmem, hstep⟩
    have hat_τ : ∀ k, ∃ a : BaseFormula S ℕ, τ k = .atom a := by
      intro k
      have hind := (hmem k).2
      cases hτ : τ k with
      | atom a => exact ⟨a, rfl⟩
      | _ =>
        rw [hτ] at hind
        simp at hind
    choose τ₀ hτ₀ using hat_τ
    refine ⟨p, τ₀, (isInfProgressing_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine (isInfTrace_def _ _ _).mpr ⟨?_, ?_⟩
      · intro k
        have ht := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
        have ht0 : P₀.treeUnfolding.tree (π₀.nodes (p + k)) =
            some (projSeq (P.treeUnfolding.seqOf (π.mem (p + k))),
              projNodeRule (P.treeUnfolding.ruleOf (π.mem (p + k)))) := by
          rw [htreeUnf, ht]
          rfl
        rw [P₀.treeUnfolding.seqOf_eq_of_tree_eq ht0]
        have hk := hmem k
        rw [hτ₀ k, CLKIDFormula.isIndPred_atom] at hk
        exact ⟨hk.1, hk.2⟩
      · intro k
        rcases hstep k with ⟨r, c, hrule, hnext, hts⟩
        have ht := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
        rw [hrule] at ht
        have ht0 : P₀.treeUnfolding.tree (π₀.nodes (p + k)) =
            some (projSeq (P.treeUnfolding.seqOf (π.mem (p + k))), .rule (projRule r)) := by
          rw [htreeUnf, ht]
          rfl
        have hu_ex := Option.isSome_iff_exists.mp
          ((P.unfoldNode_isSome_iff_mem_treeUnfolding_dom _).mpr (π.mem (p + k)))
        rcases hu_ex with ⟨cur, hcur⟩
        have hcur_ht : P.D.tree cur = some (P.treeUnfolding.seqOf (π.mem (p + k)), .rule r) := by
          rw [P.treeUnfolding_tree, hcur, Option.bind_some] at ht
          exact ht
        have hcur_dom : cur ∈ P.D.dom := (P.D.mem_dom).mpr (by simp [hcur_ht])
        have hcur_at : IsAtomicSeq (P.treeUnfolding.seqOf (π.mem (p + k))) := by
          rw [← P.D.seqOf_eq_of_tree_eq (h := hcur_dom) hcur_ht]
          exact hall_atomic cur hcur_dom
        rcases P.D.rule_valid cur _ r hcur_ht with ⟨prems, _, _, hinst⟩
        rw [hτ₀ k, hτ₀ (k + 1)] at hts
        exact ⟨projRule r, c, P₀.treeUnfolding.ruleOf_eq_of_tree_eq ht0, hnext,
          atomic_trace_project (P.D.isCutFree_def.mp hcf cur _ r hcur_ht) hcur_at hinst hts⟩
    · intro N
      rcases hinf N with ⟨k, hk, hpp⟩
      rcases (clkidIsProgressPoint_def _ _ _ _).mp hpp with ⟨r, c, hrule, hnext, hps⟩
      have ht := P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
      rw [hrule] at ht
      have ht0 : P₀.treeUnfolding.tree (π₀.nodes (p + k)) =
          some (projSeq (P.treeUnfolding.seqOf (π.mem (p + k))), .rule (projRule r)) := by
        rw [htreeUnf, ht]
        rfl
      refine ⟨k, hk, (isProgressPoint_def _ _ _ _).mpr ⟨projRule r, c,
        P₀.treeUnfolding.ruleOf_eq_of_tree_eq ht0, hnext, ?_⟩⟩
      cases r with
      | caseRule P₁ args fresh =>
        rw [hτ₀ k, hτ₀ (k + 1), clkidIsProgressStep_caseRule] at hps
        rcases hps with ⟨h0, hc, a', hd, ha'⟩
        rw [projRule, isProgressStep_caseRule]
        exact ⟨CLKIDFormula.atom.inj h0, hc, CLKIDFormula.atom.inj ha' ▸ hd⟩
      | _ =>
        have hps' := (clkidIsProgressStep_iff).mp hps
        rcases hps' with ⟨_, _, _, _, hEq, _⟩
        cases hEq
  refine (cutFreeProvableCBaseOm_def _ _ _).mpr ⟨⟨P₀, hgtc⟩, ?_, ?_⟩
  · have hroot_dom₀ : [] ∈ D₀.dom := (D₀.mem_dom).mpr D₀.root_mem
    have hroot_dom : [] ∈ P.D.dom := (P.D.mem_dom).mpr P.D.root_mem
    rw [← D₀.seqOf_nil hroot_dom₀, hseqOf hroot_dom₀ hroot_dom, P.D.seqOf_nil, hroot,
      projSeq_map_atom]
  · rw [DerivationTree.isCutFree_def]
    intro σ s r ht
    rw [hD₀_tree] at ht
    cases h0 : P.D.tree σ with
    | none => simp [h0] at ht
    | some p =>
      rcases p with ⟨s', lbl⟩
      cases lbl with
      | bud => simp [h0, projNodeRule] at ht
      | rule r' =>
        simp only [h0, Option.map_some, Option.some.injEq, Prod.mk.injEq, projNodeRule,
          NodeRule.rule.injEq] at ht
        rw [← ht.2]
        exact projRule_not_isCut r'

/-- Any cut-free `CLKID` proof of an atomic sequent `seq.map atom` yields a cut-free `Cℬ^ω` proof
of `seq`. -/
theorem clkid_cutFree_to_cbaseom_cutFree {S : InductiveSignature} {Φ : IndDefSet S}
    {seq : Sequent (BaseFormula S ℕ)}
    (h : CutFreeProvableCLKID S Φ (seq.map CLKIDFormula.atom)) :
    CutFreeProvableCBaseOm S Φ seq :=
  clkida_cutFree_to_cbaseom_cutFree (clkid_cutFree_to_clkida_cutFree h)

/-! ### Unconditional Positive Cut-Free Witnesses -/

/-- Non-degenerate atomic witness sequent `x₀ = e ⊢ TeF(x₀)` over `counterexSig`. -/
def counterexEqWitnessSequent : Sequent (BaseFormula counterexSig ℕ) where
  ant := {BaseFormula.eq (.var 0) eTerm}
  suc := {tefFormula (.var 0)}
  ant_finite := Set.finite_singleton _
  suc_finite := Set.finite_singleton _

/-- Equation lemma unfolding `counterexEqWitnessSequent`. -/
theorem counterexEqWitnessSequent_def :
    counterexEqWitnessSequent =
      ⟨{BaseFormula.eq (.var 0) eTerm}, {tefFormula (.var 0)},
        Set.finite_singleton _, Set.finite_singleton _⟩ := by
  rfl

@[simp]
theorem counterexEqWitnessSequent_ant :
    counterexEqWitnessSequent.ant = {BaseFormula.eq (.var 0) eTerm} := by
  rfl

@[simp]
theorem counterexEqWitnessSequent_suc :
    counterexEqWitnessSequent.suc = {tefFormula (.var 0)} := by
  rfl

private def witnessChildSeq : Sequent (CLKIDFormula counterexSig) where
  ant := ∅
  suc := {CLKIDFormula.atom (tefFormula eTerm)}
  ant_finite := Set.finite_empty
  suc_finite := Set.finite_singleton _

private def witnessIndIdx :
    Fin (counterexIndDefs.prods (n := 1) CounterexIndPred.tef).length := ⟨0, by decide⟩

private def witnessTree :
    Node → Option (Sequent (CLKIDFormula counterexSig) ×
      CLKIDNodeRule counterexSig counterexIndDefs)
  | [] => some (counterexEqWitnessSequent.map CLKIDFormula.atom, .rule (.eqLeft 1 2 (.var 0) eTerm))
  | [0] => some (witnessChildSeq,
      .rule (.indR (n := 1) CounterexIndPred.tef witnessIndIdx Fin.elim0))
  | _ => none

private theorem witnessTree_root_rule_valid :
    CLKIDRuleInstance .eqL counterexSig counterexIndDefs (.eqLeft 1 2 (.var 0) eTerm)
      [witnessChildSeq] (counterexEqWitnessSequent.map CLKIDFormula.atom) := by
  rw [clkidRuleInstance_eqLeft_eqL]
  let base : Sequent (CLKIDFormula counterexSig) :=
    ⟨∅, {CLKIDFormula.atom (tefFormula (.var 1))}, Set.finite_empty, Set.finite_singleton _⟩
  refine ⟨witnessChildSeq, rfl, base, ?_, ?_, ?_, ?_⟩ <;> simp [base, witnessChildSeq]

private theorem witnessTree_child_rule_valid :
    CLKIDRuleInstance .eqL counterexSig counterexIndDefs
      (.indR (n := 1) CounterexIndPred.tef witnessIndIdx Fin.elim0)
      [] witnessChildSeq := by
  have hassump : prodTeFBase.instAssumptions Fin.elim0 = [] :=
    (ProductionFor.instAssumptions_eq prodTeFBase Fin.elim0).trans
      ((congrArg₂ (· ++ ·) (ProductionFor.instOrdAssumptions_def prodTeFBase Fin.elim0)
        (ProductionFor.instIndAssumptions_def prodTeFBase Fin.elim0)).trans rfl)
  have hhead :
      BaseFormula.indPred (n := 1) CounterexIndPred.tef
        (((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get witnessIndIdx).instHeadArgs
          Fin.elim0) = tefFormula eTerm := by
    rw [tefFormula_def]
    congr 1; funext j; rw [Fin.eq_zero j]
    refine (ProductionFor.instHeadArgs_apply prodTeFBase Fin.elim0 0).trans ?_
    change eTerm.subst Fin.elim0 = eTerm; simp
  refine clkidRuleInstance_indR.mpr ⟨∅, ?_, (congrArg List.length hassump).symm,
    fun i ↦ Fin.elim0 i⟩
  rw [hhead]; ext ψ; simp [witnessChildSeq]

private def witnessD : CLKIDDerivationTree .eqL counterexSig counterexIndDefs where
  tree := witnessTree
  root_mem := rfl
  prefix_closed := fun σ₁ σ₂ h ↦ by
    rcases σ₁ with _ | ⟨_ | _, _ | _⟩ <;> simp_all [witnessTree]
  child_closed := fun σ n m hmn h ↦ by
    rcases σ with _ | ⟨_ | _, _ | _⟩ <;> cases n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; simp_all [witnessTree]
    | succ _ => simp_all [witnessTree]
  bud_no_child := fun σ seq h ↦ by
    rcases σ with _ | ⟨_ | _, _ | _⟩ <;> simp [witnessTree] at h
  rule_valid := fun σ seq r h ↦ by
    rcases σ with _ | ⟨_ | _, _ | _⟩
    · simp only [witnessTree, Option.some.injEq, Prod.mk.injEq, CLKIDNodeRule.rule.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[witnessChildSeq], fun i ↦ by rw [Fin.eq_zero i]; exact ⟨_, rfl⟩, rfl,
        witnessTree_root_rule_valid⟩
    · simp only [witnessTree, Option.some.injEq, Prod.mk.injEq, CLKIDNodeRule.rule.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], fun i ↦ Fin.elim0 i, rfl, witnessTree_child_rule_valid⟩
    all_goals simp [witnessTree] at h

private theorem witnessD_mem_dom {σ : Node} (h : σ ∈ witnessD.dom) : σ = [] ∨ σ = [0] := by
  rw [CLKIDDerivationTree.mem_dom] at h
  rcases σ with _ | ⟨_ | _, _ | _⟩ <;> simp_all [witnessD, witnessTree]

private theorem witnessD_not_bud (σ : Node) : σ ∉ witnessD.buds := by
  rw [CLKIDDerivationTree.mem_buds]
  rintro ⟨_, h⟩
  rcases σ with _ | ⟨_ | _, _ | _⟩ <;> simp [witnessD, witnessTree] at h

private def witnessPreProof : CLKIDPreProof .eqL counterexSig counterexIndDefs where
  D := witnessD
  dom_finite := ((Set.finite_singleton [0]).insert []).subset fun _ h ↦ witnessD_mem_dom h
  companion σ h := (witnessD_not_bud σ h).elim
  companion_inner σ h := (witnessD_not_bud σ h).elim
  companion_seq σ h := (witnessD_not_bud σ h).elim

private theorem witnessPreProof_gtc : CLKIDSatisfiesGTC witnessPreProof.treeUnfolding := by
  rw [clkidSatisfiesGTC_def]
  intro π
  rcases Option.isSome_iff_exists.mp
    ((witnessPreProof.unfoldNode_isSome_iff_mem_treeUnfolding_dom (π.nodes 0)).mpr (π.mem 0))
    with ⟨u₀, hu₀⟩
  rcases Option.isSome_iff_exists.mp
    ((witnessPreProof.unfoldNode_isSome_iff_mem_treeUnfolding_dom (π.nodes 2)).mpr (π.mem 2))
    with ⟨u₂, hu₂⟩
  rcases π.step 0 with ⟨c₀, hc₀⟩
  rcases π.step 1 with ⟨c₁, hc₁⟩
  rw [hc₁, hc₀, List.append_assoc, List.singleton_append, witnessPreProof.unfoldNode_append,
    hu₀, Option.bind_some, CLKIDPreProof.unfoldNodeFrom_cons] at hu₂
  cases h0 : witnessPreProof.unfoldStep u₀ c₀ with
  | none => simp [h0] at hu₂
  | some u₁ =>
    have hdom0 : u₀ ++ [c₀] ∈ witnessD.dom :=
      (witnessPreProof.unfoldStep_isSome_iff u₀ c₀).mp (by simp [h0])
    have hu1_eq : u₁ = u₀ ++ [c₀] := by
      have h' := witnessPreProof.unfoldStep_of_not_mem_buds_of_mem_dom (witnessD_not_bud _) hdom0
      rw [h0] at h'
      exact Option.some.inj h'
    have hdom1 : u₁ ++ [c₁] ∈ witnessD.dom := by
      change u₁ ++ [c₁] ∈ witnessPreProof.D.dom
      rw [← witnessPreProof.unfoldStep_isSome_iff]
      simp only [h0, Option.bind_some, CLKIDPreProof.unfoldNodeFrom_cons] at hu₂
      cases h1 : witnessPreProof.unfoldStep u₁ c₁ <;> simp [h1] at hu₂ ⊢
    rcases witnessD_mem_dom hdom0 with hnil | h0eq
    · simp at hnil
    · rw [hu1_eq, h0eq] at hdom1
      rcases witnessD_mem_dom hdom1 with h1 | h1 <;> cases h1

private theorem witnessD_isCutFree : witnessD.IsCutFree := by
  rw [CLKIDDerivationTree.isCutFree_def]
  intro σ seq r h
  rw [CLKIDRuleApp.isCut_iff]
  rintro ⟨φ, rfl⟩
  rcases σ with _ | ⟨_ | _, _ | _⟩ <;> simp [witnessD, witnessTree] at h

private def witnessProof : CLKIDProof .eqL counterexSig counterexIndDefs where
  toCLKIDPreProof := witnessPreProof
  gtc := witnessPreProof_gtc

/-- Unconditional cut-free witness proving `x₀ = e ⊢ TeF(x₀)` in `CLKID`. -/
theorem cutFree_provable_clkid_witness :
    CutFreeProvableCLKID counterexSig counterexIndDefs
      (counterexEqWitnessSequent.map CLKIDFormula.atom) := by
  refine (cutFreeProvableCLKID_def _ _ _).mpr ⟨witnessProof, ?_, witnessD_isCutFree⟩
  rw [← witnessProof.D.seqOf_nil (witnessProof.D.mem_dom.mpr witnessProof.D.root_mem)]
  exact witnessProof.D.seqOf_eq_of_tree_eq (seq := counterexEqWitnessSequent.map _) (lbl := _) rfl

/-- Unconditional cut-free witness proving `x₀ = e ⊢ TeF(x₀)` in `CLKID^ω_a`. -/
theorem cutFree_provable_clkida_witness :
    CutFreeProvableCLKIDa counterexSig counterexIndDefs
      (counterexEqWitnessSequent.map CLKIDFormula.atom) :=
  clkid_cutFree_to_clkida_cutFree cutFree_provable_clkid_witness

/-- Unconditional witness proving `x₀ = e ⊢ TeF(x₀)` in `CLKID^ω_a`. -/
theorem provable_clkida_witness :
    ProvableCLKIDa counterexSig counterexIndDefs
      (counterexEqWitnessSequent.map CLKIDFormula.atom) := by
  rcases (cutFreeProvableCLKIDa_def _ _ _).mp cutFree_provable_clkida_witness with ⟨P, hroot, _⟩
  exact (provableCLKIDa_def _ _ _).mpr ⟨P, hroot⟩

/-- Unconditional cut-free witness proving `x₀ = e ⊢ TeF(x₀)` in `Cℬ^ω`. -/
theorem cutFree_provable_cbaseom_witness :
    CutFreeProvableCBaseOm counterexSig counterexIndDefs counterexEqWitnessSequent :=
  clkid_cutFree_to_cbaseom_cutFree cutFree_provable_clkid_witness

end Papers.arxiv_2203_05791
