module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Coloring
public import Mathlib.Logic.Relation

/-!
# Syntax-Colored Proof Search, AST Polynomial Termination, and Discrepancy Analysis

Formalizes the syntax-colored proof-search step relation `ColoredProofStep` and total algorithms
`coloredProofSearch` and `coloredProve` corresponding literally to Algorithms 1–2 on `Formula.pcs`,
proves polynomial termination in structural AST complexity
(`coloredProofSearch_steps_le_astComplexity`) and counter-model soundness of failed colored proof
search (`not_valid_of_coloredProofSearch_false`), supporting the genuine-carrier counterexamples
in `Errata.lean` for the literal `Formula.pcs` and `Formula.sufoCard` discrepancies.

## Main declarations

- `Papers.arxiv_2205_02749.ColoredProofStep`, `coloredProofSearch`, `coloredProve`:
  bottom-up rule steps and total proof-search execution on syntax-colored nested sequents.
- `Papers.arxiv_2205_02749.coloredProofSearch_steps_le_astComplexity`: quadratic termination
  bound $|\varphi|_{\mathrm{AST}} \cdot (1 + |\mathcal{S}| + |\varphi|_{\mathrm{AST}})$ in
  structural AST complexity.
- `Papers.arxiv_2205_02749.not_valid_of_coloredProofSearch_false`: counter-model soundness when
  `coloredProofSearch` returns `false` for some proper coloring in `Formula.pcs`.

## Source correspondence

- `alg1.tex` (Algorithm 1, lines 3--11), `alg2.tex` (Algorithm 2 Part I, lines 3--41), and
  `alg3.tex` (Algorithm 2 Part II, lines 4--36): `ColoredProofStep`, `coloredProofSearch`,
  `coloredProve`.
- `proof-search.tex` (Theorem 3, item 2, lines 239--282):
  `not_valid_of_coloredProofSearch_false`.
- `proof-search.tex` (Theorem 4, lines 322--330):
  `coloredProofSearch_steps_le_astComplexity`.

## Formalization Notes

- On literal syntax-tree colorings `Formula.pcs`, an invalid formula whose $\Diamond_\star$
  conjunction is copied into two distinct standpoint nestings can be accepted under every proper
  coloring, and sharing subformulae can trigger exponentially many $\Box_s$ steps relative to
  $|\mathrm{sufo}(\varphi)|$. Both discrepancies are repaired in `ProofSearch.lean` via
  component-indexed colorings.
-/

public section

namespace Papers.arxiv_2205_02749

universe u v

/-- Single bottom-up rule step of $\mathtt{ProofSearch}_{\mathcal{V}}$ on a colored nested sequent
with no active atomic clash. -/
inductive ColoredProofStep {P : Type u} {S : Type v} (star : S) :
    ColoredSequent P S → ColoredSequent P S → Prop where
  | orStep {Φ : ColoredSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {φc ψc : ColoredFormula P S} :
      ¬ Φ.HasActiveClash →
      ColoredFormula.or φc ψc .active ∈ Φ.component i →
      ¬ (φc ∈ Φ.component i ∧ ψc ∈ Φ.component i) →
      ColoredProofStep star Φ (Φ.addFormulas i (φc ::ₘ {ψc}))
  | andLeftStep {Φ : ColoredSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {φc ψc : ColoredFormula P S} :
      ¬ Φ.HasActiveClash →
      ColoredFormula.and φc ψc .active ∈ Φ.component i →
      φc.color = .active →
      ψc.color = .inactive →
      φc ∉ Φ.component i →
      ColoredProofStep star Φ (Φ.addFormulas i {φc})
  | andRightStep {Φ : ColoredSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {φc ψc : ColoredFormula P S} :
      ¬ Φ.HasActiveClash →
      ColoredFormula.and φc ψc .active ∈ Φ.component i →
      φc.color = .inactive →
      ψc.color = .active →
      ψc ∉ Φ.component i →
      ColoredProofStep star Φ (Φ.addFormulas i {ψc})
  | diaStep {Φ : ColoredSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {j : Fin Φ.nestings.length} {s : S} {φc : ColoredFormula P S} :
      ¬ Φ.HasActiveClash →
      ColoredFormula.dia s φc .active ∈ Φ.component i →
      (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
        s = star ∨ ReachInGamma Φ.antecedent star s) →
      φc ∉ (Φ.nestings.get j).formulas →
      ColoredProofStep star Φ (Φ.addFormulas j.succ {φc})
  | diaStarStep {Φ : ColoredSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {φc : ColoredFormula P S} :
      ¬ Φ.HasActiveClash →
      ColoredFormula.dia star φc .active ∈ Φ.component i →
      φc ∉ Φ.root →
      ColoredProofStep star Φ (Φ.addFormulas 0 {φc})
  | boxStep {Φ : ColoredSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {s : S} {φc : ColoredFormula P S} {π' : ℕ+} :
      ¬ Φ.HasActiveClash →
      ColoredFormula.box s φc .active ∈ Φ.component i →
      (∀ j : Fin Φ.nestings.length,
        (Φ.nestings.get j).standpoint = s → φc ∉ (Φ.nestings.get j).formulas) →
      (∀ N ∈ Φ.nestings, N.label ≠ π') →
      ColoredProofStep star Φ (Φ.appendNesting s {φc} π')
  | nestStep {Φ : ColoredSequent P S} {s : S} {π' : ℕ+} :
      ¬ Φ.HasActiveClash →
      (∀ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint ≠ s) →
      (∀ N ∈ Φ.nestings, N.label ≠ π') →
      ColoredProofStep star Φ (Φ.appendNesting s 0 π')

/-! ### Invariants, AST Polynomial Termination, and Total Proof-Search Execution -/

section ProofSearch
variable {P : Type u} {S : Type v}

theorem ColoredProofStep.antecedent_eq {star : S} {Φ Φ' : ColoredSequent P S}
    (h : ColoredProofStep star Φ Φ') : Φ'.antecedent = Φ.antecedent := by
  cases h <;> simp

theorem ColoredProofStep.mem_root_of_mem {star : S} {Φ Φ' : ColoredSequent P S}
    (h : ColoredProofStep star Φ Φ') {ψc : ColoredFormula P S} (hm : ψc ∈ Φ.root) :
    ψc ∈ Φ'.root := by
  cases h with
  | @orStep i _ _ _ _ _ =>
    refine Fin.cases ?_ ?_ i <;> simp [hm]
  | @andLeftStep i _ _ _ _ _ _ _ | @andRightStep i _ _ _ _ _ _ _ =>
    refine Fin.cases ?_ ?_ i <;> simp [hm]
  | diaStep _ _ _ _ => simp [hm]
  | diaStarStep _ _ _ => simp [hm]
  | boxStep _ _ _ _ => simp [hm]
  | nestStep _ _ _ => simp [hm]

theorem mem_root_of_reflTransGen_step {star : S} {Φ Φ' : ColoredSequent P S}
    (h : Relation.ReflTransGen (ColoredProofStep star) Φ Φ') {ψc : ColoredFormula P S}
    (hm : ψc ∈ Φ.root) : ψc ∈ Φ'.root := by
  induction h with
  | refl => exact hm
  | tail _ hstep ih => exact hstep.mem_root_of_mem ih

theorem ColoredProofStep.length_nestings_le {star : S} {Φ Φ' : ColoredSequent P S}
    (h : ColoredProofStep star Φ Φ') : Φ'.nestings.length ≤ Φ.nestings.length + 1 := by
  cases h <;> simp

theorem ColoredSequent.properlyColored_initial (Γ : Finset (Sharpening S))
    {φc : ColoredFormula P S} (hφ : φc.IsProperlyColored) :
    (ColoredSequent.initial Γ φc).ProperlyColored := by
  rw [ColoredSequent.initial_def, ColoredSequent.properlyColored_iff]
  intro i ψc hmem
  refine Fin.cases ?_ ?_ i hmem
  · simp only [ColoredSequent.component_zero, Multiset.mem_singleton]
    rintro rfl; exact hφ
  · intro j; exact Fin.elim0 j

private lemma properlyColored_addFormulas {Φ : ColoredSequent P S}
    {i : Fin (Φ.nestings.length + 1)} {Δ : Multiset (ColoredFormula P S)}
    (hΦ : Φ.ProperlyColored) (hΔ : ∀ χc ∈ Δ, χc.IsProperlyColored) :
    (Φ.addFormulas i Δ).ProperlyColored := by
  rw [ColoredSequent.properlyColored_iff] at hΦ
  refine Fin.cases ?_ ?_ i
  · rw [ColoredSequent.addFormulas_zero, ColoredSequent.properlyColored_iff]
    intro k ψc hmem
    refine Fin.cases ?_ ?_ k hmem
    · simp only [ColoredSequent.component_zero, Multiset.mem_add]
      rintro (hd | hr)
      · exact hΔ ψc hd
      · exact hΦ 0 ψc (by simpa using hr)
    · intro j hj
      exact hΦ j.succ ψc (by simpa using hj)
  · intro j
    rw [ColoredSequent.addFormulas_succ, ColoredSequent.properlyColored_iff]
    intro k ψc hmem
    refine Fin.cases ?_ ?_ k hmem
    · intro hr
      exact hΦ 0 ψc (by simpa using hr)
    · intro j' hj'
      simp only [ColoredSequent.component_succ, List.get_eq_getElem, List.getElem_set] at hj'
      split_ifs at hj' with heq
      · simp only [Multiset.mem_add] at hj'
        rcases hj' with hd | hn
        · exact hΔ ψc hd
        · exact hΦ j.succ ψc (by simpa [List.get_eq_getElem] using hn)
      · have hj'_lt : j'.1 < Φ.nestings.length := by simpa using j'.2
        refine hΦ (Fin.succ ⟨j'.1, hj'_lt⟩) ψc ?_
        rw [ColoredSequent.component_succ]
        simpa [List.get_eq_getElem] using hj'

private lemma properlyColored_appendNesting {Φ : ColoredSequent P S} {s : S}
    {Δ : Multiset (ColoredFormula P S)} {π' : ℕ+}
    (hΦ : Φ.ProperlyColored) (hΔ : ∀ χc ∈ Δ, χc.IsProperlyColored) :
    (Φ.appendNesting s Δ π').ProperlyColored := by
  rw [ColoredSequent.properlyColored_iff] at hΦ
  rw [ColoredSequent.appendNesting_def, ColoredSequent.properlyColored_iff]
  intro k ψc hmem
  refine Fin.cases ?_ ?_ k hmem
  · intro hr; exact hΦ 0 ψc (by simpa using hr)
  · intro j hj
    simp only [ColoredSequent.component_succ, List.get_eq_getElem] at hj
    by_cases hlt : j.1 < Φ.nestings.length
    · rw [List.getElem_append_left hlt] at hj
      refine hΦ (Fin.succ ⟨j.1, hlt⟩) ψc ?_
      rw [ColoredSequent.component_succ]
      simpa [List.get_eq_getElem] using hj
    · have heq : j.1 = Φ.nestings.length := by
        have := j.2; simp at this; omega
      rw [List.getElem_append_right (Nat.le_of_eq heq.symm)] at hj
      simp only [heq, Nat.sub_self, List.getElem_singleton] at hj
      exact hΔ ψc hj

theorem ColoredProofStep.properlyColored {star : S} {Φ Φ' : ColoredSequent P S}
    (h : ColoredProofStep star Φ Φ') (hΦ : Φ.ProperlyColored) : Φ'.ProperlyColored := by
  have hcomp := (ColoredSequent.properlyColored_iff Φ).mp hΦ
  cases h with
  | orStep _ hmem _ =>
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp (hcomp _ _ hmem)
    rw [ColoredFormula.erase_or] at hpc
    cases hpc with
    | or _ ha hb =>
      refine properlyColored_addFormulas hΦ ?_
      intro χc hχ
      rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · rw [ColoredFormula.isProperlyColored_iff, ha.erase_eq]; exact ha
      · rw [Multiset.mem_singleton.mp hχ', ColoredFormula.isProperlyColored_iff, hb.erase_eq]
        exact hb
  | andLeftStep _ hmem hca _ _ =>
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp (hcomp _ _ hmem)
    rw [ColoredFormula.erase_and] at hpc
    cases hpc with
    | andActiveLeft ha _ =>
      refine properlyColored_addFormulas hΦ fun χc hχ ↦ ?_
      rw [Multiset.mem_singleton.mp hχ, ColoredFormula.isProperlyColored_iff, ha.erase_eq]
      exact ha
    | andActiveRight ha _ =>
      rw [ha.color_eq] at hca; cases hca
  | andRightStep _ hmem _ hcb _ =>
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp (hcomp _ _ hmem)
    rw [ColoredFormula.erase_and] at hpc
    cases hpc with
    | andActiveLeft _ hb =>
      rw [hb.color_eq] at hcb; cases hcb
    | andActiveRight _ hb =>
      refine properlyColored_addFormulas hΦ fun χc hχ ↦ ?_
      rw [Multiset.mem_singleton.mp hχ, ColoredFormula.isProperlyColored_iff, hb.erase_eq]
      exact hb
  | diaStep _ hmem _ _ =>
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp (hcomp _ _ hmem)
    rw [ColoredFormula.erase_dia] at hpc
    cases hpc with
    | dia _ _ ha =>
      refine properlyColored_addFormulas hΦ fun χc hχ ↦ ?_
      rw [Multiset.mem_singleton.mp hχ, ColoredFormula.isProperlyColored_iff, ha.erase_eq]
      exact ha
  | diaStarStep _ hmem _ =>
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp (hcomp _ _ hmem)
    rw [ColoredFormula.erase_dia] at hpc
    cases hpc with
    | dia _ _ ha =>
      refine properlyColored_addFormulas hΦ fun χc hχ ↦ ?_
      rw [Multiset.mem_singleton.mp hχ, ColoredFormula.isProperlyColored_iff, ha.erase_eq]
      exact ha
  | boxStep _ hmem _ _ =>
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp (hcomp _ _ hmem)
    rw [ColoredFormula.erase_box] at hpc
    cases hpc with
    | box _ _ ha =>
      refine properlyColored_appendNesting hΦ fun χc hχ ↦ ?_
      rw [Multiset.mem_singleton.mp hχ, ColoredFormula.isProperlyColored_iff, ha.erase_eq]
      exact ha
  | nestStep _ _ _ =>
    exact properlyColored_appendNesting hΦ fun _ hχ ↦ by simp at hχ

private def inUniverse (U : Finset (ColoredFormula P S)) (Φ : ColoredSequent P S) : Prop :=
  (∀ ψc ∈ Φ.root, ψc ∈ U) ∧ ∀ N ∈ Φ.nestings, ∀ ψc ∈ N.formulas, ψc ∈ U

private lemma mem_u_of_component {U : Finset (ColoredFormula P S)} {Φ : ColoredSequent P S}
    (hU : inUniverse U Φ) {i : Fin (Φ.nestings.length + 1)} {ψc : ColoredFormula P S}
    (hm : ψc ∈ Φ.component i) : ψc ∈ U := by
  refine Fin.cases ?_ ?_ i hm
  · intro hr; exact hU.1 ψc (by simpa using hr)
  · intro j hj; exact hU.2 (Φ.nestings.get j) (List.get_mem _ _) ψc (by simpa using hj)

private lemma inUniverse_addFormulas {U : Finset (ColoredFormula P S)} {Φ : ColoredSequent P S}
    {i : Fin (Φ.nestings.length + 1)} {Δ : Multiset (ColoredFormula P S)}
    (hU : inUniverse U Φ) (hΔ : ∀ χc ∈ Δ, χc ∈ U) : inUniverse U (Φ.addFormulas i Δ) := by
  refine Fin.cases ?_ ?_ i
  · rw [ColoredSequent.addFormulas_zero]
    refine ⟨fun ψc hm ↦ ?_, hU.2⟩
    rcases Multiset.mem_add.mp hm with hd | hr
    · exact hΔ ψc hd
    · exact hU.1 ψc hr
  · intro j
    rw [ColoredSequent.addFormulas_succ]
    refine ⟨hU.1, fun N hN ψc hm ↦ ?_⟩
    rcases List.mem_or_eq_of_mem_set hN with hmem | rfl
    · exact hU.2 N hmem ψc hm
    · rcases Multiset.mem_add.mp hm with hd | hn
      · exact hΔ ψc hd
      · exact hU.2 (Φ.nestings.get j) (List.get_mem _ _) ψc hn

private lemma inUniverse_step [DecidableEq P] [DecidableEq S]
    {U : Finset (ColoredFormula P S)} (hclosed : ∀ ψc ∈ U, ψc.subformulas ⊆ U)
    {star : S} {Φ Φ' : ColoredSequent P S} (h : ColoredProofStep star Φ Φ')
    (hU : inUniverse U Φ) : inUniverse U Φ' := by
  cases h with
  | orStep _ hmem _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · simp
    · rw [Multiset.mem_singleton.mp hχ']; simp
  | andLeftStep _ hmem _ _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | andRightStep _ hmem _ _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | diaStep _ hmem _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | diaStarStep _ hmem _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | boxStep _ hmem _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    rw [ColoredSequent.appendNesting_def]
    refine ⟨hU.1, fun N hN ψc hm ↦ ?_⟩
    rcases List.mem_append.mp hN with hmem' | hsing
    · exact hU.2 N hmem' ψc hm
    · rw [List.mem_singleton.mp hsing] at hm
      rw [Multiset.mem_singleton.mp hm]
      exact hsub (by simp)
  | nestStep _ _ _ =>
    rw [ColoredSequent.appendNesting_def]
    refine ⟨hU.1, fun N hN ψc hm ↦ ?_⟩
    rcases List.mem_append.mp hN with hmem' | hsing
    · exact hU.2 N hmem' ψc hm
    · rw [List.mem_singleton.mp hsing] at hm; simp at hm

section TerminationMeasure

private noncomputable def remNest [Fintype S] (Φ : ColoredSequent P S) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : S ↦ ∀ N ∈ Φ.nestings, N.standpoint ≠ s).card

private def isBoxActive : ColoredFormula P S → Bool
  | .box _ _ .active => true
  | _ => false

private def isStepActive : ColoredFormula P S → Bool
  | .or _ _ .active | .and _ _ .active | .dia _ _ .active => true
  | _ => false

private def boxSet (U : Finset (ColoredFormula P S)) : Finset (ColoredFormula P S) :=
  U.filter fun ψc ↦ isBoxActive ψc

private def stepSet (U : Finset (ColoredFormula P S)) : Finset (ColoredFormula P S) :=
  U.filter fun ψc ↦ isStepActive ψc

private noncomputable def satBoxSet (U : Finset (ColoredFormula P S))
    (Φ : ColoredSequent P S) : Finset (ColoredFormula P S) := by
  classical
  exact (boxSet U).filter fun ψc ↦
    match ψc with
    | .box s ac .active => ∃ N ∈ Φ.nestings, N.standpoint = s ∧ ac ∈ N.formulas
    | _ => False

private noncomputable def remBox (U : Finset (ColoredFormula P S)) (Φ : ColoredSequent P S) : ℕ :=
  (boxSet U).card - (satBoxSet U Φ).card

private def localSat (Mf : Multiset (ColoredFormula P S)) : ColoredFormula P S → Prop
  | .or ac bc .active => ac ∈ Mf ∧ bc ∈ Mf
  | .and ac bc .active => (ac.color = .active ∧ ac ∈ Mf) ∨ (bc.color = .active ∧ bc ∈ Mf)
  | .dia _ ac .active => ac ∈ Mf
  | _ => False

private noncomputable def compSatCount (U : Finset (ColoredFormula P S))
    (Mf : Multiset (ColoredFormula P S)) : ℕ := by
  classical
  exact ((stepSet U).filter fun ψc ↦ localSat Mf ψc).card

private noncomputable def satPairs (U : Finset (ColoredFormula P S)) (Φ : ColoredSequent P S) : ℕ :=
  ((Φ.root :: Φ.nestings.map ColoredNesting.formulas).map (compSatCount U)).sum

private noncomputable def stepPotential [Fintype S] (U : Finset (ColoredFormula P S))
    (Kmax : ℕ) (Φ : ColoredSequent P S) : ℕ :=
  remNest Φ + remBox U Φ + (Kmax * (stepSet U).card - satPairs U Φ)

private lemma sum_map_compSatCount_le (U : Finset (ColoredFormula P S)) :
    ∀ L : List (Multiset (ColoredFormula P S)),
      (L.map (compSatCount U)).sum ≤ L.length * (stepSet U).card
  | [] => by simp
  | Mf :: rest => by
    classical
    have hhead : compSatCount U Mf ≤ (stepSet U).card := Finset.card_filter_le _ _
    have htail := sum_map_compSatCount_le U rest
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]; omega

private lemma satPairs_le (U : Finset (ColoredFormula P S)) (Φ : ColoredSequent P S) :
    satPairs U Φ ≤ (Φ.nestings.length + 1) * (stepSet U).card := by
  simpa [satPairs] using
    sum_map_compSatCount_le U (Φ.root :: Φ.nestings.map ColoredNesting.formulas)

private lemma compSatCount_lt_of_new {U : Finset (ColoredFormula P S)}
    {M₁ M₂ : Multiset (ColoredFormula P S)} (hsub : ∀ x ∈ M₁, x ∈ M₂)
    {ψ₀ : ColoredFormula P S} (hψ₀ : ψ₀ ∈ stepSet U)
    (hnot : ¬ localSat M₁ ψ₀) (hyes : localSat M₂ ψ₀) :
    compSatCount U M₁ + 1 ≤ compSatCount U M₂ := by
  classical
  refine Nat.succ_le_of_lt (Finset.card_lt_card ?_)
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun ψc h ↦ ?_, fun heq ↦ ?_⟩
  · rw [Finset.mem_filter] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases ψc with _ | _ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | _ | ⟨s, a, c⟩ <;> try exact h.2
    · cases c with
      | active => exact ⟨hsub _ h.2.1, hsub _ h.2.2⟩
      | inactive => exact h.2
    · cases c with
      | active =>
        rcases h.2 with ⟨ha, hm⟩ | ⟨hb, hm⟩
        · exact Or.inl ⟨ha, hsub _ hm⟩
        · exact Or.inr ⟨hb, hsub _ hm⟩
      | inactive => exact h.2
    · cases c with
      | active => exact hsub _ h.2
      | inactive => exact h.2
  · have hm : ψ₀ ∈ (stepSet U).filter (fun ψc ↦ localSat M₂ ψc) :=
      Finset.mem_filter.mpr ⟨hψ₀, hyes⟩
    rw [← heq, Finset.mem_filter] at hm; exact hnot hm.2

private lemma sum_map_lt_set {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α) (k : ℕ) (hk : k < xs.length) (y : α),
      f xs[k] + 1 ≤ f y → (xs.map f).sum + 1 ≤ ((xs.set k y).map f).sum
  | [], _, hk, _, _ => by simp at hk
  | _ :: xs, 0, _, y, hy => by
    simp only [List.getElem_cons_zero, List.set_cons_zero, List.map_cons, List.sum_cons] at hy ⊢
    omega
  | _ :: xs, k + 1, hk, y, hy => by
    have ih := sum_map_lt_set f xs k (Nat.lt_of_succ_lt_succ hk) y (by simpa using hy)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega

private lemma satPairs_lt_addFormulas {U : Finset (ColoredFormula P S)} {Φ : ColoredSequent P S}
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (ColoredFormula P S))
    {ψ₀ : ColoredFormula P S} (hψ₀ : ψ₀ ∈ stepSet U)
    (hnot : ¬ localSat (Φ.component i) ψ₀) (hyes : localSat (Δ + Φ.component i) ψ₀) :
    satPairs U Φ + 1 ≤ satPairs U (Φ.addFormulas i Δ) := by
  have hcomp : compSatCount U (Φ.component i) + 1 ≤ compSatCount U (Δ + Φ.component i) :=
    compSatCount_lt_of_new (fun _ hx ↦ Multiset.mem_add.mpr (Or.inr hx)) hψ₀ hnot hyes
  refine Fin.cases ?_ ?_ i hcomp
  · intro h0
    simp only [ColoredSequent.component_zero] at h0
    simp only [satPairs, ColoredSequent.addFormulas_zero, List.map_cons, List.sum_cons]; omega
  · intro j hj
    simp only [ColoredSequent.component_succ, List.get_eq_getElem] at hj
    simp only [satPairs, ColoredSequent.addFormulas_succ, List.map_cons, List.sum_cons]
    have hmap :
        (Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩).map ColoredNesting.formulas =
          (Φ.nestings.map ColoredNesting.formulas).set j.1 (Δ + Φ.nestings[j.1].formulas) := by
      rw [List.map_set]; rfl
    rw [hmap]
    have hsum := sum_map_lt_set (compSatCount U) (Φ.nestings.map ColoredNesting.formulas)
      j.1 (by simp [j.2]) (Δ + Φ.nestings[j.1].formulas) (by simpa using hj)
    omega

private lemma remNest_addFormulas [Fintype S] (Φ : ColoredSequent P S)
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (ColoredFormula P S)) :
    remNest (Φ.addFormulas i Δ) = remNest Φ := by
  classical
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [ColoredSequent.addFormulas_zero]; rfl
  · dsimp only [remNest]; congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ColoredSequent.addFormulas_succ]
    constructor
    · intro hs N hN
      rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
      by_cases hkj : j.1 = k
      · subst hkj
        have hmem := List.getElem_mem (l := Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩) (n := j.1) (by simp [j.2])
        simpa [List.get_eq_getElem] using hs _ hmem
      · have hmem := List.getElem_mem (l := Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩) (n := k) (by simp [hk])
        simpa [List.getElem_set, hkj] using hs _ hmem
    · intro hs N hN
      rcases List.mem_or_eq_of_mem_set hN with hm | rfl
      · exact hs N hm
      · exact hs (Φ.nestings.get j) (List.get_mem _ _)

private lemma remBox_addFormulas_le (U : Finset (ColoredFormula P S)) (Φ : ColoredSequent P S)
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (ColoredFormula P S)) :
    remBox U (Φ.addFormulas i Δ) ≤ remBox U Φ := by
  classical
  refine Nat.sub_le_sub_left (Finset.card_le_card fun ψc h ↦ ?_) _
  rw [satBoxSet, Finset.mem_filter] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases ψc with _ | _ | _ | _ | ⟨s, ac, c⟩ | _ <;> try exact h.2
  cases c <;> try exact h.2
  rcases h.2 with ⟨N, hN, rfl, hmac⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [ColoredSequent.addFormulas_zero]; exact ⟨N, hN, rfl, hmac⟩
  · rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
    refine ⟨((Φ.addFormulas j.succ Δ).nestings)[k]'(by simp [hk]), List.getElem_mem _, ?_⟩
    simp only [ColoredSequent.addFormulas_succ, List.getElem_set, List.get_eq_getElem]
    split_ifs with heq
    · subst heq; exact ⟨rfl, Multiset.mem_add.mpr (Or.inr hmac)⟩
    · exact ⟨rfl, hmac⟩

private lemma potential_addFormulas_step [Fintype S] {U : Finset (ColoredFormula P S)}
    {Kmax : ℕ} {Φ : ColoredSequent P S} (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (ColoredFormula P S)) {ψ₀ : ColoredFormula P S} (hψ₀ : ψ₀ ∈ stepSet U)
    (hnot : ¬ localSat (Φ.component i) ψ₀) (hyes : localSat (Δ + Φ.component i) ψ₀)
    (hK : Φ.nestings.length + remNest Φ + remBox U Φ + 1 ≤ Kmax) :
    ((Φ.addFormulas i Δ).nestings.length + remNest (Φ.addFormulas i Δ) +
        remBox U (Φ.addFormulas i Δ) + 1 ≤ Kmax) ∧
      stepPotential U Kmax (Φ.addFormulas i Δ) + 1 ≤ stepPotential U Kmax Φ := by
  have hremN := remNest_addFormulas Φ i Δ
  have hremB := remBox_addFormulas_le U Φ i Δ
  have hlen : (Φ.addFormulas i Δ).nestings.length = Φ.nestings.length := by simp
  have hK' : (Φ.addFormulas i Δ).nestings.length + remNest (Φ.addFormulas i Δ) +
      remBox U (Φ.addFormulas i Δ) + 1 ≤ Kmax := by omega
  have hsp := satPairs_lt_addFormulas (U := U) i Δ hψ₀ hnot hyes
  have hub : satPairs U (Φ.addFormulas i Δ) ≤ Kmax * (stepSet U).card :=
    (satPairs_le U _).trans (Nat.mul_le_mul_right _ (by omega))
  exact ⟨hK', by simp only [stepPotential]; omega⟩

private lemma potential_step_lt [Fintype S] {U : Finset (ColoredFormula P S)}
    {Kmax : ℕ} {star : S} {Φ Φ' : ColoredSequent P S}
    (hstep : ColoredProofStep star Φ Φ') (hU : inUniverse U Φ)
    (hK : Φ.nestings.length + remNest Φ + remBox U Φ + 1 ≤ Kmax) :
    (Φ'.nestings.length + remNest Φ' + remBox U Φ' + 1 ≤ Kmax) ∧
      stepPotential U Kmax Φ' + 1 ≤ stepPotential U Kmax Φ := by
  classical
  cases hstep with
  | @orStep i φc ψc _ hmem hnot =>
    exact potential_addFormulas_step i (φc ::ₘ {ψc})
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩) hnot (by simp [localSat]) hK
  | @andLeftStep i φc ψc _ hmem hca hcb hnot =>
    exact potential_addFormulas_step i {φc}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simp [localSat, hca, hcb, hnot]) (by simp [localSat, hca]) hK
  | @andRightStep i φc ψc _ hmem hca hcb hnot =>
    exact potential_addFormulas_step i {ψc}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simp [localSat, hca, hcb, hnot]) (by simp [localSat, hcb]) hK
  | @diaStep _ j s φc _ hmem _ hnot =>
    exact potential_addFormulas_step j.succ {φc}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simpa [localSat] using hnot) (by simp [localSat]) hK
  | @diaStarStep _ φc _ hmem hnot =>
    exact potential_addFormulas_step 0 {φc}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simpa [localSat] using hnot) (by simp [localSat]) hK
  | @boxStep _ s φc π' _ hmem hnone _ =>
    have hremN : remNest (Φ.appendNesting s {φc} π') ≤ remNest Φ := by
      dsimp only [remNest]
      refine Finset.card_le_card fun t ht ↦ ?_
      rw [Finset.mem_filter] at ht ⊢
      simp only [ColoredSequent.appendNesting_nestings] at ht
      exact ⟨ht.1, fun N hN ↦ ht.2 N (List.mem_append_left _ hN)⟩
    have hsatB_lt : (satBoxSet U Φ).card + 1 ≤
        (satBoxSet U (Φ.appendNesting s {φc} π')).card := by
      refine Nat.succ_le_of_lt (Finset.card_lt_card ?_)
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun ψc h ↦ ?_, fun heq ↦ ?_⟩
      · rw [satBoxSet, Finset.mem_filter] at h ⊢
        refine ⟨h.1, ?_⟩
        rcases ψc with _ | _ | _ | _ | ⟨s', ac, c⟩ | _ <;> try exact h.2
        cases c <;> try exact h.2
        rcases h.2 with ⟨N, hN, hs', hmac⟩
        simp only [ColoredSequent.appendNesting_nestings]
        exact ⟨N, List.mem_append_left _ hN, hs', hmac⟩
      · have hboxU : ColoredFormula.box s φc .active ∈ boxSet U :=
          Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩
        have hin : ColoredFormula.box s φc .active ∈
            satBoxSet U (Φ.appendNesting s {φc} π') :=
          Finset.mem_filter.mpr ⟨hboxU, ⟨⟨s, {φc}, π'⟩, by simp, rfl, by simp⟩⟩
        rw [← heq, satBoxSet, Finset.mem_filter] at hin
        rcases hin.2 with ⟨N, hN, hNs, hNφ⟩
        rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
        exact hnone ⟨k, hk⟩ hNs hNφ
    have hsatB_ub : (satBoxSet U (Φ.appendNesting s {φc} π')).card ≤ (boxSet U).card :=
      Finset.card_filter_le _ _
    have hremB : remBox U (Φ.appendNesting s {φc} π') + 1 ≤ remBox U Φ := by
      simp only [remBox]; omega
    have hlen : (Φ.appendNesting s {φc} π').nestings.length = Φ.nestings.length + 1 := by simp
    have hK' : (Φ.appendNesting s {φc} π').nestings.length +
        remNest (Φ.appendNesting s {φc} π') +
        remBox U (Φ.appendNesting s {φc} π') + 1 ≤ Kmax := by omega
    have hsp_ge : satPairs U Φ ≤ satPairs U (Φ.appendNesting s {φc} π') := by
      simp [satPairs, List.map_append, List.sum_append]
    have hub : satPairs U (Φ.appendNesting s {φc} π') ≤ Kmax * (stepSet U).card :=
      (satPairs_le U _).trans (Nat.mul_le_mul_right _ (by omega))
    exact ⟨hK', by simp only [stepPotential]; omega⟩
  | @nestStep s π' _ hnone _ =>
    have hremN : remNest (Φ.appendNesting s 0 π') + 1 ≤ remNest Φ := by
      dsimp only [remNest]
      refine Nat.succ_le_of_lt (Finset.card_lt_card ?_)
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at ht ⊢
        simp only [ColoredSequent.appendNesting_nestings] at ht
        exact ⟨ht.1, fun N hN ↦ ht.2 N (List.mem_append_left _ hN)⟩
      · have hs_old : s ∈ Finset.univ.filter
            (fun t : S ↦ ∀ N ∈ Φ.nestings, N.standpoint ≠ t) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ s, fun N hN ↦ ?_⟩
          rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
          exact hnone ⟨k, hk⟩
        rw [← heq, Finset.mem_filter] at hs_old
        exact hs_old.2 ⟨s, 0, π'⟩ (by simp) rfl
    have hremB : remBox U (Φ.appendNesting s 0 π') ≤ remBox U Φ := by
      refine Nat.sub_le_sub_left (Finset.card_le_card fun ψc h ↦ ?_) _
      rw [satBoxSet, Finset.mem_filter] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases ψc with _ | _ | _ | _ | ⟨s', ac, c⟩ | _ <;> try exact h.2
      cases c <;> try exact h.2
      rcases h.2 with ⟨N, hN, hs', hmac⟩
      simp only [ColoredSequent.appendNesting_nestings]
      exact ⟨N, List.mem_append_left _ hN, hs', hmac⟩
    have hlen : (Φ.appendNesting s 0 π').nestings.length = Φ.nestings.length + 1 := by simp
    have hK' : (Φ.appendNesting s 0 π').nestings.length +
        remNest (Φ.appendNesting s 0 π') +
        remBox U (Φ.appendNesting s 0 π') + 1 ≤ Kmax := by omega
    have hsp_ge : satPairs U Φ ≤ satPairs U (Φ.appendNesting s 0 π') := by
      simp [satPairs, List.map_append, List.sum_append]
    have hub : satPairs U (Φ.appendNesting s 0 π') ≤ Kmax * (stepSet U).card :=
      (satPairs_le U _).trans (Nat.mul_le_mul_right _ (by omega))
    exact ⟨hK', by simp only [stepPotential]; omega⟩

private def atomLeaf : ColoredFormula P S → ColoredFormula P S
  | .atom p c => .atom p c
  | .negAtom p c => .negAtom p c
  | .or φc _ _ | .and φc _ _ | .box _ φc _ | .dia _ φc _ => atomLeaf φc

private lemma atomLeaf_mem_subformulas [DecidableEq P] [DecidableEq S]
    (φc : ColoredFormula P S) : atomLeaf φc ∈ φc.subformulas := by
  induction φc with
  | atom _ _ | negAtom _ _ => simp [atomLeaf]
  | or _ _ _ ih _ | and _ _ _ ih _ | box _ _ _ ih | dia _ _ _ ih => simp [atomLeaf, ih]

private lemma not_box_or_step_atomLeaf (φc : ColoredFormula P S) :
    isBoxActive (atomLeaf φc) = false ∧ isStepActive (atomLeaf φc) = false := by
  induction φc with
  | atom _ _ | negAtom _ _ => exact ⟨rfl, rfl⟩
  | or _ _ _ ih _ | and _ _ _ ih _ | box _ _ _ ih | dia _ _ _ ih => exact ih

private lemma card_boxSet_add_stepSet_lt [DecidableEq P] [DecidableEq S]
    (φc : ColoredFormula P S) :
    (boxSet φc.subformulas).card + (stepSet φc.subformulas).card + 1 ≤ φc.astSize := by
  have hdisj : Disjoint (boxSet φc.subformulas) (stepSet φc.subformulas) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rw [boxSet, Finset.mem_filter] at hx; rw [stepSet, Finset.mem_filter] at hy
    cases x <;> simp [isBoxActive, isStepActive] at hx hy
  have hunion :
      insert (atomLeaf φc) (boxSet φc.subformulas ∪ stepSet φc.subformulas) ⊆
        φc.subformulas := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact atomLeaf_mem_subformulas φc
    · rcases Finset.mem_union.mp hx' with hb | hs
      · exact (Finset.mem_filter.mp hb).1
      · exact (Finset.mem_filter.mp hs).1
  have hnotmem : atomLeaf φc ∉ boxSet φc.subformulas ∪ stepSet φc.subformulas := by
    rcases not_box_or_step_atomLeaf φc with ⟨hb, hs⟩
    rintro hm
    rcases Finset.mem_union.mp hm with hmb | hms
    · rw [boxSet, Finset.mem_filter, hb] at hmb; simp at hmb
    · rw [stepSet, Finset.mem_filter, hs] at hms; simp at hms
  have hcard1 := Finset.card_le_card hunion
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj] at hcard1
  have hcard2 := φc.card_subformulas_le_astSize
  omega

private noncomputable def nextColoredStep [Fintype S] (star : S)
    (Φ : ColoredSequent P S) : Option (ColoredSequent P S) := by
  classical
  exact
    if h₁ : ∃ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
        ColoredFormula.or φc ψc .active ∈ Φ.component i ∧
          ¬ (φc ∈ Φ.component i ∧ ψc ∈ Φ.component i) then
      some (Φ.addFormulas h₁.choose
        (h₁.choose_spec.choose ::ₘ {h₁.choose_spec.choose_spec.choose}))
    else if h₂ : ∃ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
        ColoredFormula.and φc ψc .active ∈ Φ.component i ∧
          φc.color = .active ∧ ψc.color = .inactive ∧ φc ∉ Φ.component i then
      some (Φ.addFormulas h₂.choose {h₂.choose_spec.choose})
    else if h₃ : ∃ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
        ColoredFormula.and φc ψc .active ∈ Φ.component i ∧
          φc.color = .inactive ∧ ψc.color = .active ∧ ψc ∉ Φ.component i then
      some (Φ.addFormulas h₃.choose {h₃.choose_spec.choose_spec.choose})
    else if h₄ : ∃ (i : Fin (Φ.nestings.length + 1)) (j : Fin Φ.nestings.length)
        (s : S) (φc : ColoredFormula P S),
        ColoredFormula.dia s φc .active ∈ Φ.component i ∧
          (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
            s = star ∨ ReachInGamma Φ.antecedent star s) ∧
          φc ∉ (Φ.nestings.get j).formulas then
      some (Φ.addFormulas h₄.choose_spec.choose.succ
        {h₄.choose_spec.choose_spec.choose_spec.choose})
    else if h₅ : ∃ (i : Fin (Φ.nestings.length + 1)) (φc : ColoredFormula P S),
        ColoredFormula.dia star φc .active ∈ Φ.component i ∧ φc ∉ Φ.root then
      some (Φ.addFormulas 0 {h₅.choose_spec.choose})
    else if h₆ : ∃ (i : Fin (Φ.nestings.length + 1)) (s : S) (φc : ColoredFormula P S),
        ColoredFormula.box s φc .active ∈ Φ.component i ∧
          ∀ j : Fin Φ.nestings.length,
            (Φ.nestings.get j).standpoint = s → φc ∉ (Φ.nestings.get j).formulas then
      some (Φ.appendNesting h₆.choose_spec.choose {h₆.choose_spec.choose_spec.choose} Φ.freshLabel)
    else if h₇ : ∃ s : S, ∀ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint ≠ s then
      some (Φ.appendNesting h₇.choose 0 Φ.freshLabel)
    else
      none

private lemma nextColoredStep_some [Fintype S] {star : S} {Φ Φ' : ColoredSequent P S}
    (hnoclash : ¬ Φ.HasActiveClash) (hsome : nextColoredStep star Φ = some Φ') :
    ColoredProofStep star Φ Φ' := by
  classical
  dsimp only [nextColoredStep] at hsome
  split_ifs at hsome with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · cases hsome; have hs := h₁.choose_spec.choose_spec.choose_spec
    exact ColoredProofStep.orStep (star := star) hnoclash hs.1 hs.2
  · cases hsome; have hs := h₂.choose_spec.choose_spec.choose_spec
    exact ColoredProofStep.andLeftStep (star := star) hnoclash hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  · cases hsome; have hs := h₃.choose_spec.choose_spec.choose_spec
    exact ColoredProofStep.andRightStep (star := star) hnoclash hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  · cases hsome; have hs := h₄.choose_spec.choose_spec.choose_spec.choose_spec
    exact ColoredProofStep.diaStep hnoclash hs.1 hs.2.1 hs.2.2
  · cases hsome; have hs := h₅.choose_spec.choose_spec
    exact ColoredProofStep.diaStarStep hnoclash hs.1 hs.2
  · cases hsome; have hs := h₆.choose_spec.choose_spec.choose_spec
    exact ColoredProofStep.boxStep (star := star) hnoclash
      hs.1 hs.2 (fun _ hN ↦ Φ.ne_freshLabel_of_mem hN)
  · cases hsome
    exact ColoredProofStep.nestStep (star := star) hnoclash
      h₇.choose_spec (fun _ hN ↦ Φ.ne_freshLabel_of_mem hN)

private lemma nextColoredStep_none [Fintype S] {star : S} {Φ : ColoredSequent P S}
    (hnoclash : ¬ Φ.HasActiveClash) (hprop : Φ.ProperlyColored)
    (hnone : nextColoredStep star Φ = none) : Φ.IsSaturated star := by
  classical
  dsimp only [nextColoredStep] at hnone
  split_ifs at hnone with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [ColoredSequent.isSaturated_def]
  refine ⟨fun i p hp hnp ↦ hnoclash ((ColoredSequent.hasActiveClash_iff Φ).mpr ⟨i, p, hp, hnp⟩),
    fun i φc ψc hm ↦ Classical.byContradiction fun hn ↦ h₁ ⟨i, φc, ψc, hm, hn⟩, ?_,
    fun i s φc j hm hr ↦ Classical.byContradiction fun hn ↦ h₄ ⟨i, j, s, φc, hm, hr, hn⟩,
    fun i φc hm ↦ Classical.byContradiction fun hn ↦ h₅ ⟨i, φc, hm, hn⟩, ?_, ?_⟩
  · intro i φc ψc hmem
    have hpc := (ColoredFormula.isProperlyColored_iff _).mp
      ((ColoredSequent.properlyColored_iff Φ).mp hprop i _ hmem)
    rw [ColoredFormula.erase_and] at hpc
    cases hpc with
    | andActiveLeft ha hb =>
      exact Or.inl ⟨ha.color_eq, Classical.byContradiction fun hn ↦
        h₂ ⟨i, φc, ψc, hmem, ha.color_eq, hb.color_eq, hn⟩⟩
    | andActiveRight ha hb =>
      exact Or.inr ⟨hb.color_eq, Classical.byContradiction fun hn ↦
        h₃ ⟨i, φc, ψc, hmem, ha.color_eq, hb.color_eq, hn⟩⟩
  · intro i s φc hmem; by_contra hnot; push Not at hnot; exact h₆ ⟨i, s, φc, hmem, hnot⟩
  · intro s; by_contra hnot; push Not at hnot; exact h₇ ⟨s, hnot⟩

private noncomputable def coloredProofSearchAux [Fintype S] (star : S) :
    ℕ → ColoredSequent P S → Bool × ColoredSequent P S × ℕ
  | 0, Φ => by classical exact (decide Φ.HasActiveClash, Φ, 0)
  | fuel + 1, Φ => by
    classical
    exact
      if Φ.HasActiveClash then (true, Φ, 0)
      else if Φ.IsSaturated star then (false, Φ, 0)
      else
        match nextColoredStep star Φ with
        | none => (false, Φ, 0)
        | some Φ' =>
          let res := coloredProofSearchAux star fuel Φ'
          (res.1, res.2.1, res.2.2 + 1)

private noncomputable def sequentClosure [DecidableEq P] [DecidableEq S]
    (Φ : ColoredSequent P S) : Finset (ColoredFormula P S) :=
  (Φ.root.toFinset ∪ (Φ.nestings.toFinset.biUnion fun N ↦ N.formulas.toFinset)).biUnion
    ColoredFormula.subformulas

private lemma sequentClosure_closed [DecidableEq P] [DecidableEq S] (Φ : ColoredSequent P S) :
    ∀ ψc ∈ sequentClosure Φ, ψc.subformulas ⊆ sequentClosure Φ := by
  intro ψc hψ χc hχ
  rw [sequentClosure, Finset.mem_biUnion] at hψ ⊢
  rcases hψ with ⟨θc, hθ, hψθ⟩
  exact ⟨θc, hθ, ColoredFormula.subformulas_subset_of_mem hψθ hχ⟩

private lemma inUniverse_sequentClosure [DecidableEq P] [DecidableEq S]
    (Φ : ColoredSequent P S) : inUniverse (sequentClosure Φ) Φ := by
  refine ⟨fun ψc h ↦ Finset.mem_biUnion.mpr
      ⟨ψc, Finset.mem_union.mpr (Or.inl (Multiset.mem_toFinset.mpr h)),
        ColoredFormula.self_mem_subformulas ψc⟩,
    fun N hN ψc h ↦ Finset.mem_biUnion.mpr
      ⟨ψc, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨N, List.mem_toFinset.mpr hN, Multiset.mem_toFinset.mpr h⟩)),
        ColoredFormula.self_mem_subformulas ψc⟩⟩

private noncomputable def topFuel [Fintype S] [DecidableEq P] [DecidableEq S]
    (Φ : ColoredSequent P S) : ℕ :=
  let U := sequentClosure Φ
  stepPotential U (Φ.nestings.length + remNest Φ + remBox U Φ + 1) Φ + 1

private lemma coloredProofSearchAux_spec [Fintype S] [DecidableEq P] [DecidableEq S]
    {U : Finset (ColoredFormula P S)} (hclosed : ∀ ψc ∈ U, ψc.subformulas ⊆ U)
    {Kmax : ℕ} (star : S) :
    ∀ (fuel : ℕ) (Φ : ColoredSequent P S),
      inUniverse U Φ →
      Φ.nestings.length + remNest Φ + remBox U Φ + 1 ≤ Kmax →
      stepPotential U Kmax Φ < fuel →
      Relation.ReflTransGen (ColoredProofStep star) Φ (coloredProofSearchAux star fuel Φ).2.1 ∧
      (coloredProofSearchAux star fuel Φ).2.2 ≤ stepPotential U Kmax Φ ∧
      (coloredProofSearchAux star fuel Φ).2.1.nestings.length ≤
        Φ.nestings.length + (coloredProofSearchAux star fuel Φ).2.2 ∧
      ((coloredProofSearchAux star fuel Φ).1 = true →
        (coloredProofSearchAux star fuel Φ).2.1.HasActiveClash) ∧
      ((coloredProofSearchAux star fuel Φ).1 = false → Φ.ProperlyColored →
        (coloredProofSearchAux star fuel Φ).2.1.IsSaturated star ∧
          (coloredProofSearchAux star fuel Φ).2.1.ProperlyColored)
  | 0, _, _, _, hlt => by omega
  | fuel + 1, Φ, hU, hK, hlt => by
    classical
    simp only [coloredProofSearchAux]
    split_ifs with hclash hsat
    · exact ⟨.refl, Nat.zero_le _, Nat.le_refl _, fun _ ↦ hclash, fun hf _ ↦ by simp at hf⟩
    · exact ⟨.refl, Nat.zero_le _, Nat.le_refl _, fun ht ↦ by simp at ht,
        fun _ hp ↦ ⟨hsat, hp⟩⟩
    · cases hnext : nextColoredStep star Φ with
      | none =>
        exact ⟨.refl, Nat.zero_le _, Nat.le_refl _, fun ht ↦ by simp at ht,
          fun _ hp ↦ ⟨nextColoredStep_none hclash hp hnext, hp⟩⟩
      | some Φ' =>
        have hstep : ColoredProofStep star Φ Φ' := nextColoredStep_some hclash hnext
        have hU' : inUniverse U Φ' := inUniverse_step hclosed hstep hU
        rcases potential_step_lt hstep hU hK with ⟨hK', hpot⟩
        have ih := coloredProofSearchAux_spec hclosed star fuel Φ' hU' hK' (by omega)
        have hlen := hstep.length_nestings_le
        dsimp only
        exact ⟨.head hstep ih.1, by omega, by omega,
          ih.2.2.2.1, fun hf hp ↦ ih.2.2.2.2 hf (hstep.properlyColored hp)⟩

end TerminationMeasure

/-- Total execution of $\mathtt{ProofSearch}_{\mathcal{V}}$, returning `(accepted, finalSequent,
recursiveCalls)`. -/
noncomputable def coloredProofSearch [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (Φ : ColoredSequent P S) : Bool × ColoredSequent P S × ℕ :=
  coloredProofSearchAux star (topFuel Φ) Φ

/-- Total execution of $\mathtt{Prove}_{\mathcal{V}}(\Gamma \vdash \varphi)$, accepting precisely
when $\mathtt{ProofSearch}_{\mathcal{V}}(\Gamma \vdash \widetilde{\varphi}) = \mathtt{True}$ for
every proper coloring $\widetilde{\varphi} \in \mathrm{pcs}(\varphi)$. -/
noncomputable def coloredProve [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (I : StandpointImplication P S) : Bool := by
  classical
  exact decide (∀ φc ∈ I.succedent.pcs,
    (coloredProofSearch star (ColoredSequent.initial I.antecedent φc)).1 = true)

lemma coloredProve_def [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (I : StandpointImplication P S) :
    coloredProve star I = by
      classical
      exact decide (∀ φc ∈ I.succedent.pcs,
        (coloredProofSearch star (ColoredSequent.initial I.antecedent φc)).1 = true) := by rfl

@[simp]
theorem coloredProve_eq_true_iff [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (I : StandpointImplication P S) :
    coloredProve star I = true ↔
      ∀ φc ∈ I.succedent.pcs,
        (coloredProofSearch star (ColoredSequent.initial I.antecedent φc)).1 = true := by
  classical
  rw [coloredProve_def star I, decide_eq_true_eq]

@[simp]
theorem coloredProve_eq_false_iff [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (I : StandpointImplication P S) :
    coloredProve star I = false ↔
      ∃ φc ∈ I.succedent.pcs,
        (coloredProofSearch star (ColoredSequent.initial I.antecedent φc)).1 = false := by
  rw [← Bool.not_eq_true, coloredProve_eq_true_iff star I]; push Not; simp

theorem coloredProofSearch_reaches [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (Φ : ColoredSequent P S) :
    Relation.ReflTransGen (ColoredProofStep star) Φ (coloredProofSearch star Φ).2.1 :=
  (coloredProofSearchAux_spec (sequentClosure_closed Φ) star (topFuel Φ) Φ
    (inUniverse_sequentClosure Φ) (Nat.le_refl _) (Nat.lt_succ_self _)).1

theorem coloredProofSearch_nestings_le [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (Φ : ColoredSequent P S) :
    (coloredProofSearch star Φ).2.1.nestings.length ≤
      Φ.nestings.length + (coloredProofSearch star Φ).2.2 :=
  (coloredProofSearchAux_spec (sequentClosure_closed Φ) star (topFuel Φ) Φ
    (inUniverse_sequentClosure Φ) (Nat.le_refl _) (Nat.lt_succ_self _)).2.2.1

theorem coloredProofSearch_true_hasActiveClash [Fintype S] [DecidableEq P] [DecidableEq S]
    {star : S} {Φ : ColoredSequent P S} (ht : (coloredProofSearch star Φ).1 = true) :
    (coloredProofSearch star Φ).2.1.HasActiveClash :=
  (coloredProofSearchAux_spec (sequentClosure_closed Φ) star (topFuel Φ) Φ
    (inUniverse_sequentClosure Φ) (Nat.le_refl _) (Nat.lt_succ_self _)).2.2.2.1 ht

theorem coloredProofSearch_false_isSaturated [Fintype S] [DecidableEq P] [DecidableEq S]
    {star : S} {Φ : ColoredSequent P S} (hf : (coloredProofSearch star Φ).1 = false)
    (hp : Φ.ProperlyColored) :
    (coloredProofSearch star Φ).2.1.IsSaturated star ∧
      (coloredProofSearch star Φ).2.1.ProperlyColored :=
  (coloredProofSearchAux_spec (sequentClosure_closed Φ) star (topFuel Φ) Φ
    (inUniverse_sequentClosure Φ) (Nat.le_refl _) (Nat.lt_succ_self _)).2.2.2.2 hf hp

/-- Polynomial termination bound in structural AST complexity: on any initial colored sequent
$\Gamma \vdash \widetilde{\varphi}$ with $\widetilde{\varphi} \in \mathrm{pcs}(\varphi)$, the
number of recursive calls in `coloredProofSearch` is at most
$|\varphi|_{\mathrm{AST}} \cdot (1 + |\mathcal{S}| + |\varphi|_{\mathrm{AST}})$. -/
theorem coloredProofSearch_steps_le_astComplexity [Fintype S] [DecidableEq P] [DecidableEq S]
    (star : S) (Γ : Finset (Sharpening S)) {φ : Formula P S} {φc : ColoredFormula P S}
    (hφc : φc ∈ φ.pcs) :
    (coloredProofSearch star (ColoredSequent.initial Γ φc)).2.2 ≤
      φ.astSize * (1 + Fintype.card S + φ.astSize) := by
  have hUeq : sequentClosure (ColoredSequent.initial Γ φc) = φc.subformulas := by
    ext ψc
    simp only [sequentClosure, ColoredSequent.initial_root, ColoredSequent.initial_nestings,
      Multiset.toFinset_singleton, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty,
      Finset.singleton_biUnion]
  have hspec := (coloredProofSearchAux_spec
    (sequentClosure_closed (ColoredSequent.initial Γ φc)) star
    (topFuel (ColoredSequent.initial Γ φc)) (ColoredSequent.initial Γ φc)
    (inUniverse_sequentClosure (ColoredSequent.initial Γ φc))
    (Nat.le_refl _) (Nat.lt_succ_self _)).2.1
  change (coloredProofSearch star (ColoredSequent.initial Γ φc)).2.2 ≤ _ at hspec
  rw [hUeq] at hspec
  have hN : remNest (ColoredSequent.initial Γ φc) ≤ Fintype.card S := by
    classical exact Finset.card_le_univ _
  have hB : remBox φc.subformulas (ColoredSequent.initial Γ φc) ≤
      (boxSet φc.subformulas).card := Nat.sub_le _ _
  have hsum := card_boxSet_add_stepSet_lt φc
  have hast : φc.astSize = φ.astSize := by
    rw [← φc.astSize_erase, Formula.erase_of_mem_pcs hφc]
  set K₀ := (ColoredSequent.initial Γ φc).nestings.length +
      remNest (ColoredSequent.initial Γ φc) +
      remBox φc.subformulas (ColoredSequent.initial Γ φc) + 1
  have hlen₀ : (ColoredSequent.initial Γ φc).nestings.length = 0 := by simp
  have hK₀ : K₀ ≤ 1 + Fintype.card S + φ.astSize := by omega
  have hpot : stepPotential φc.subformulas K₀ (ColoredSequent.initial Γ φc) ≤
      K₀ * (1 + (stepSet φc.subformulas).card) := by
    simp only [stepPotential, Nat.mul_add, Nat.mul_one]; omega
  have hmul : K₀ * (1 + (stepSet φc.subformulas).card) ≤
      (1 + Fintype.card S + φ.astSize) * φ.astSize :=
    Nat.mul_le_mul hK₀ (by omega)
  rw [Nat.mul_comm (1 + Fintype.card S + φ.astSize) φ.astSize] at hmul
  exact hspec.trans (hpot.trans hmul)

/-- Counter-model soundness of failed colored proof search: if
$\mathtt{ProofSearch}_{\mathcal{V}}(\Gamma \vdash \widetilde{\varphi}) = \mathtt{False}$ for some
proper coloring $\widetilde{\varphi} \in \mathrm{pcs}(\varphi)$ (under the nested-sequent
antecedent condition that $\star \preceq s \in \Gamma \Rightarrow s = \star$), then
$\Gamma \vdash \varphi$ is invalid. -/
theorem not_valid_of_coloredProofSearch_false [Fintype S] [DecidableEq P] [DecidableEq S]
    {star : S} {Γ : Finset (Sharpening S)} {φ : Formula P S} {φc : ColoredFormula P S}
    (hφc : φc ∈ φ.pcs) (hΓ : ∀ γ ∈ Γ, γ.lhs = star → γ.rhs = star)
    (hf : (coloredProofSearch star (ColoredSequent.initial Γ φc)).1 = false) :
    ¬ (⟨Γ, φ⟩ : StandpointImplication P S).Valid star := by
  have hp₀ : (ColoredSequent.initial Γ φc).ProperlyColored :=
    ColoredSequent.properlyColored_initial Γ (Formula.isProperlyColored_of_mem_pcs hφc)
  rcases coloredProofSearch_false_isSaturated hf hp₀ with ⟨hsat, hprop⟩
  have hreach := coloredProofSearch_reaches star (ColoredSequent.initial Γ φc)
  let Φ' := (coloredProofSearch star (ColoredSequent.initial Γ φc)).2.1
  have hmem : φc ∈ Φ'.root := mem_root_of_reflTransGen_step hreach (by simp)
  have hAntEq : Φ'.antecedent = Γ := by
    have haux : ∀ {A B : ColoredSequent P S},
        Relation.ReflTransGen (ColoredProofStep star) A B → B.antecedent = A.antecedent := by
      intro A B hr; induction hr with | refl => rfl | tail _ hs ih => rw [hs.antecedent_eq, ih]
    simpa using haux hreach
  have hAnt : (Φ'.counterModel star hsat).SatisfiesAntecedent Γ :=
    hAntEq ▸ Φ'.counterModel_satisfiesAntecedent hsat (hAntEq ▸ hΓ)
  have hfalse : ¬ φ.Satisfies (Φ'.counterModel star hsat) 0 := by
    rw [← Formula.erase_of_mem_pcs hφc]
    exact Φ'.not_satisfies_counterModel hsat hprop 0 φc (by simpa using hmem)
  exact fun hvalid ↦ hfalse (hvalid _ (Φ'.counterModel star hsat) 0 hAnt)

end ProofSearch

end Papers.arxiv_2205_02749
