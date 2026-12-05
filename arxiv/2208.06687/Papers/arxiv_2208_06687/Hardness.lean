module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Miltzow, Miloš Stojaković,
   "Avoider-Enforcer Game is NP-hard", arXiv:2208.06687 (v1), https://arxiv.org/abs/2208.06687.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06687.Equivalence
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and NP-Hardness of Strict Avoider–Enforcer Games

Formalizes the polynomial-time computability of the 3-SAT reduction and the main
$\mathrm{NP}$-hardness theorem (`\label{thm:strict}`, Theorem 1) for strict Avoider–Enforcer
positional games, covering both starting-player conventions (`avoiderFirst = false` and
`avoiderFirst = true`) as well as instances whose losing sets all have cardinality at most $6$:

- **Decision languages**: `strictAvoiderEnforcerLanguage` and the bounded-hyperedge variant
  `strictAvoiderEnforcerBoundedLanguage` over `Computability.SetCoverInstance` encoded via
  `Computability.encodeSetCover`.
- **Polynomial-time reduction**: proves `computableInPolyTime_threeSATToAvoiderEnforcer` and
  `computableInPolyTime_threeSATToAvoiderEnforcerAvoiderFirst` via finite-alphabet bounded unary
  iteration (`Computability.ComputableInPolyTime.build_bool_list`, `.build_flatMap_bool`).
- **Main Theorem**: establishes polynomial-time many-one reductions from
  `Computability.threeSATLanguage` (`polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcer`,
  `polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcerBounded_six`) and deduces unconditional
  $\mathrm{NP}$-hardness (`strictAvoiderEnforcerLanguage_isNPHard`,
  `strictAvoiderEnforcerBoundedLanguage_six_isNPHard`).
- **Non-vacuity witnesses**: exhibits concrete yes- and no-instances in
  `strictAvoiderEnforcerBoundedLanguage avoiderFirst 6`
  (`exists_mem_and_not_mem_strictAvoiderEnforcerLanguage`).

## Main declarations

- `strictAvoiderEnforcerLanguage`, `strictAvoiderEnforcerLanguage_def`,
  `mem_strictAvoiderEnforcerLanguage_iff`, `strictAvoiderEnforcerBoundedLanguage`,
  `strictAvoiderEnforcerBoundedLanguage_def`, `mem_strictAvoiderEnforcerBoundedLanguage_iff`
- `computableInPolyTime_threeSATToAvoiderEnforcer`,
  `computableInPolyTime_threeSATToAvoiderEnforcerAvoiderFirst`
- `polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcer`,
  `polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcerBounded_six`,
  `strictAvoiderEnforcerLanguage_isNPHard`,
  `strictAvoiderEnforcerBoundedLanguage_six_isNPHard`,
  `exists_mem_and_not_mem_strictAvoiderEnforcerLanguage`

## Source correspondence

- `main.tex` (`arXiv:2208.06687v1`), Section 1 (Theorem
  `\label{thm:strict}`, lines 115–128) and Section `\label{sec:NP}` (lines 214–322).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06687

/-! ### Section 1: Strict Avoider–Enforcer Decision Languages -/

section DecisionLanguages

/-- Decision language of finite hypergraphs `H : Computability.SetCoverInstance` on which Avoider
has a winning strategy in the strict Avoider–Enforcer game with starting-player flag
`avoiderFirst` (`true` = Avoider moves first, `false` = Enforcer moves first). -/
def strictAvoiderEnforcerLanguage (avoiderFirst : Bool) : Set Computability.SetCoverInstance :=
  {H | Combinatorics.AvoiderWins Finset.univ
    (Combinatorics.StrictAvoiderLoses (Set.range H.sets)) avoiderFirst}

/-- Definitional unfolding of `strictAvoiderEnforcerLanguage`. -/
lemma strictAvoiderEnforcerLanguage_def (avoiderFirst : Bool) :
    strictAvoiderEnforcerLanguage avoiderFirst =
      {H : Computability.SetCoverInstance | Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range H.sets)) avoiderFirst} := rfl

/-- Membership characterization for `strictAvoiderEnforcerLanguage`. -/
@[simp, grind =]
lemma mem_strictAvoiderEnforcerLanguage_iff {avoiderFirst : Bool}
    {H : Computability.SetCoverInstance} :
    H ∈ strictAvoiderEnforcerLanguage avoiderFirst ↔
      Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range H.sets)) avoiderFirst := Iff.rfl

/-- Decision language of finite hypergraphs `H : Computability.SetCoverInstance` whose losing sets
all have cardinality at most `maxEdgeCard` and on which Avoider wins the strict Avoider–Enforcer
game with starting-player flag `avoiderFirst`. -/
def strictAvoiderEnforcerBoundedLanguage (avoiderFirst : Bool) (maxEdgeCard : ℕ) :
    Set Computability.SetCoverInstance :=
  {H | (∀ j : Fin H.numSets, (H.sets j).card ≤ maxEdgeCard) ∧
    Combinatorics.AvoiderWins Finset.univ
      (Combinatorics.StrictAvoiderLoses (Set.range H.sets)) avoiderFirst}

/-- Definitional unfolding of `strictAvoiderEnforcerBoundedLanguage`. -/
lemma strictAvoiderEnforcerBoundedLanguage_def (avoiderFirst : Bool) (maxEdgeCard : ℕ) :
    strictAvoiderEnforcerBoundedLanguage avoiderFirst maxEdgeCard =
      {H : Computability.SetCoverInstance |
        (∀ j : Fin H.numSets, (H.sets j).card ≤ maxEdgeCard) ∧
        Combinatorics.AvoiderWins Finset.univ
          (Combinatorics.StrictAvoiderLoses (Set.range H.sets)) avoiderFirst} := rfl

/-- Membership characterization for `strictAvoiderEnforcerBoundedLanguage`. -/
@[simp, grind =]
lemma mem_strictAvoiderEnforcerBoundedLanguage_iff {avoiderFirst : Bool} {maxEdgeCard : ℕ}
    {H : Computability.SetCoverInstance} :
    H ∈ strictAvoiderEnforcerBoundedLanguage avoiderFirst maxEdgeCard ↔
      (∀ j : Fin H.numSets, (H.sets j).card ≤ maxEdgeCard) ∧
      Combinatorics.AvoiderWins Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range H.sets)) avoiderFirst := Iff.rfl

end DecisionLanguages

/-! ### Section 2: Polynomial-Time Computability of the 3-SAT Reduction -/

section PolyTimeComputability

private def reductionEntryBool (Φ : Computability.ThreeSATInstance) (j v : ℕ) : Bool :=
  if decide (j < 4 * Φ.numVars) then
    decide (v / 4 = j / 4) && !(decide (v = j))
  else
    let k := j - 4 * Φ.numVars
    let v1 := Computability.clauseLit1Var Φ k
    let p1 := Computability.clauseLit1Pol Φ k
    let v2 := Computability.clauseLit2Var Φ k
    let p2 := Computability.clauseLit2Pol Φ k
    let v3 := Computability.clauseLit3Var Φ k
    let p3 := Computability.clauseLit3Pol Φ k
    decide (v = 4 * v1 + 3) || decide (v = 4 * v2 + 3) || decide (v = 4 * v3 + 3) ||
      decide (v = 4 * v1 + (if p1 then 2 else 1)) ||
      decide (v = 4 * v2 + (if p2 then 2 else 1)) ||
      decide (v = 4 * v3 + (if p3 then 2 else 1))

private lemma reductionEntryBool_eq_mem (Φ : Computability.ThreeSATInstance)
    (j : Fin (threeSATToAvoiderEnforcer Φ).numSets)
    (v : Fin (threeSATToAvoiderEnforcer Φ).numElems) :
    reductionEntryBool Φ j.1 v.1 = decide (v ∈ (threeSATToAvoiderEnforcer Φ).sets j) := by
  revert j v
  rw [threeSATToAvoiderEnforcer_def]
  intro j v
  dsimp only
  rw [reductionEntryBool]
  by_cases hj : j.1 < 4 * Φ.numVars
  · simp only [hj, decide_true, ↓reduceDIte, ↓reduceIte, boxTriple_def, Finset.mem_erase,
      mem_boxFinset_iff, boxOf_val, Fin.ext_iff, Bool.decide_and, and_comm]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff, boxVertex_val]
    omega
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    have hj2 : j.1 < 4 * Φ.numVars + Φ.clauses.length := j.2
    have hk : j.1 - 4 * Φ.numVars < Φ.clauses.length := by omega
    rw [clauseLosingSet_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, boxVertex_val,
      Computability.clauseLit1Var_of_lt hk, Computability.clauseLit1Pol_of_lt hk,
      Computability.clauseLit2Var_of_lt hk, Computability.clauseLit2Pol_of_lt hk,
      Computability.clauseLit3Var_of_lt hk, Computability.clauseLit3Pol_of_lt hk,
      Bool.decide_or, Bool.or_assoc]
    have hLitVal : ∀ (idx : Fin Φ.numVars) (pol : Bool),
        (litVertex idx (!pol)).1 = 4 * idx.1 + (if pol then 2 else 1) := by
      intro idx pol
      cases pol <;> rfl
    rw [hLitVal, hLitVal, hLitVal]
    rfl

private lemma reductionEntryBoolAF_eq_mem (Φ : Computability.ThreeSATInstance)
    (j : Fin (threeSATToAvoiderEnforcerAvoiderFirst Φ).numSets)
    (v : Fin (threeSATToAvoiderEnforcerAvoiderFirst Φ).numElems) :
    (decide (v.1 < 4 * Φ.numVars) && reductionEntryBool Φ j.1 v.1) =
      decide (v ∈ (threeSATToAvoiderEnforcerAvoiderFirst Φ).sets j) := by
  revert j v
  rw [threeSATToAvoiderEnforcerAvoiderFirst_def]
  intro j v
  dsimp only
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc]
  by_cases hvLt : v.1 < 4 * Φ.numVars
  · simp only [hvLt, decide_true, Bool.true_and]
    have hMemEq : (∃ x : Fin (4 * Φ.numVars),
        x ∈ (threeSATToAvoiderEnforcer Φ).sets j ∧ x.1 = v.1) ↔
          (⟨v.1, hvLt⟩ : Fin (4 * Φ.numVars)) ∈ (threeSATToAvoiderEnforcer Φ).sets j :=
      ⟨fun ⟨x, hx, hEq⟩ ↦ (Fin.ext hEq : x = ⟨v.1, hvLt⟩) ▸ hx,
       fun h ↦ ⟨⟨v.1, hvLt⟩, h, rfl⟩⟩
    rw [reductionEntryBool_eq_mem Φ j ⟨v.1, hvLt⟩, decide_eq_decide]
    exact hMemEq.symm
  · simp only [hvLt, decide_false, Bool.false_and, false_eq_decide_iff]
    rintro ⟨x, _, hEq⟩
    exact hvLt (hEq ▸ x.2)

private lemma numElems_threeSATToAvoiderEnforcer (Φ : Computability.ThreeSATInstance) :
    (threeSATToAvoiderEnforcer Φ).numElems = 4 * Φ.numVars := by
  rw [threeSATToAvoiderEnforcer_def]

private lemma numSets_threeSATToAvoiderEnforcer (Φ : Computability.ThreeSATInstance) :
    (threeSATToAvoiderEnforcer Φ).numSets = 4 * Φ.numVars + Φ.clauses.length := by
  rw [threeSATToAvoiderEnforcer_def]

private lemma numElems_threeSATToAvoiderEnforcerAvoiderFirst (Φ : Computability.ThreeSATInstance) :
    (threeSATToAvoiderEnforcerAvoiderFirst Φ).numElems = 4 * Φ.numVars + 1 := by
  rw [threeSATToAvoiderEnforcerAvoiderFirst_def]

private lemma numSets_threeSATToAvoiderEnforcerAvoiderFirst (Φ : Computability.ThreeSATInstance) :
    (threeSATToAvoiderEnforcerAvoiderFirst Φ).numSets = 4 * Φ.numVars + Φ.clauses.length := by
  rw [threeSATToAvoiderEnforcerAvoiderFirst_def]

private lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma flatMap_finRange_eq_range_ae {α : Type*} (n : ℕ) (f : ℕ → List α)
    (g : Fin n → List α) (h : ∀ j : Fin n, g j = f j.1) :
    (List.finRange n).flatMap g = (List.range n).flatMap f := by
  rw [← map_val_finRange n, List.flatMap_map]
  exact List.flatMap_congr fun j _ ↦ h j

private lemma map_finRange_eq_range_ae {α : Type*} (n : ℕ) (f : ℕ → α)
    (g : Fin n → α) (h : ∀ v : Fin n, g v = f v.1) :
    (List.finRange n).map g = (List.range n).map f := by
  rw [← map_val_finRange n, List.map_map]
  exact List.map_congr_left fun v _ ↦ h v

private lemma computableInPolyTime_reductionEntryBool :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList Computability.encodeThreeSAT Computability.unaryUnit)
        Computability.unaryUnit)
      Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ reductionEntryBool q.1.1 q.1.2 q.2) := by
  let enc1 := Computability.encodeProdList Computability.encodeThreeSAT Computability.unaryUnit
  let enc2 := Computability.encodeProdList enc1 Computability.unaryUnit
  have hΦ : Computability.ComputableInPolyTime enc2 Computability.encodeThreeSAT
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) :=
    (Computability.computableInPolyTime_fst enc1 Computability.unaryUnit).comp
      (Computability.computableInPolyTime_fst Computability.encodeThreeSAT Computability.unaryUnit)
  have hj : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    (Computability.computableInPolyTime_fst enc1 Computability.unaryUnit).comp
      (Computability.computableInPolyTime_snd Computability.encodeThreeSAT Computability.unaryUnit)
  have hv : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ q.2) :=
    Computability.computableInPolyTime_snd enc1 Computability.unaryUnit
  have hn : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ q.1.1.numVars) :=
    hΦ.comp Computability.computableInPolyTime_numVars_threeSAT
  have h4n : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ 4 * q.1.1.numVars) :=
    ((Computability.computableInPolyTime_const enc2 Computability.unaryUnit 4).prodMk hn).comp
      Computability.computableInPolyTime_mul_unary
  have hCond : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ decide (q.1.2 < 4 * q.1.1.numVars)) :=
    (hj.prodMk h4n).comp Computability.computableInPolyTime_lt_unary
  have hc4 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun _ : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ 4) :=
    Computability.computableInPolyTime_const enc2 Computability.unaryUnit 4
  have hc3 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun _ : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ 3) :=
    Computability.computableInPolyTime_const enc2 Computability.unaryUnit 3
  have hc2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun _ : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ 2) :=
    Computability.computableInPolyTime_const enc2 Computability.unaryUnit 2
  have hc1 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun _ : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ 1) :=
    Computability.computableInPolyTime_const enc2 Computability.unaryUnit 1
  have hBoxBranch : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        decide (q.2 / 4 = q.1.2 / 4) && !(decide (q.2 = q.1.2))) :=
    ((((hv.prodMk hc4).comp Computability.computableInPolyTime_div_unary).prodMk
        ((hj.prodMk hc4).comp Computability.computableInPolyTime_div_unary)).comp
      Computability.computableInPolyTime_eq_unary).and
      (((hv.prodMk hj).comp Computability.computableInPolyTime_eq_unary).not)
  have hk : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ q.1.2 - 4 * q.1.1.numVars) :=
    (hj.prodMk h4n).comp Computability.computableInPolyTime_sub_unary
  have hΦk : Computability.ComputableInPolyTime enc2
      (Computability.encodeProdList Computability.encodeThreeSAT Computability.unaryUnit)
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        (q.1.1, q.1.2 - 4 * q.1.1.numVars)) := hΦ.prodMk hk
  have hv1 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        Computability.clauseLit1Var q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    hΦk.comp Computability.computableInPolyTime_clauseLit1Var
  have hp1 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        Computability.clauseLit1Pol q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    hΦk.comp Computability.computableInPolyTime_clauseLit1Pol
  have hv2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        Computability.clauseLit2Var q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    hΦk.comp Computability.computableInPolyTime_clauseLit2Var
  have hp2 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        Computability.clauseLit2Pol q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    hΦk.comp Computability.computableInPolyTime_clauseLit2Pol
  have hv3 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        Computability.clauseLit3Var q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    hΦk.comp Computability.computableInPolyTime_clauseLit3Var
  have hp3 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        Computability.clauseLit3Pol q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    hΦk.comp Computability.computableInPolyTime_clauseLit3Pol
  have h4v1 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q ↦ 4 * Computability.clauseLit1Var q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    (hc4.prodMk hv1).comp Computability.computableInPolyTime_mul_unary
  have h4v2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q ↦ 4 * Computability.clauseLit2Var q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    (hc4.prodMk hv2).comp Computability.computableInPolyTime_mul_unary
  have h4v3 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q ↦ 4 * Computability.clauseLit3Var q.1.1 (q.1.2 - 4 * q.1.1.numVars)) :=
    (hc4.prodMk hv3).comp Computability.computableInPolyTime_mul_unary
  have hs1 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q ↦
        decide (q.2 = 4 * Computability.clauseLit1Var q.1.1 (q.1.2 - 4 * q.1.1.numVars) + 3)) :=
    (hv.prodMk ((h4v1.prodMk hc3).comp Computability.computableInPolyTime_add_unary)).comp
      Computability.computableInPolyTime_eq_unary
  have hs2 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q ↦
        decide (q.2 = 4 * Computability.clauseLit2Var q.1.1 (q.1.2 - 4 * q.1.1.numVars) + 3)) :=
    (hv.prodMk ((h4v2.prodMk hc3).comp Computability.computableInPolyTime_add_unary)).comp
      Computability.computableInPolyTime_eq_unary
  have hs3 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q ↦
        decide (q.2 = 4 * Computability.clauseLit3Var q.1.1 (q.1.2 - 4 * q.1.1.numVars) + 3)) :=
    (hv.prodMk ((h4v3.prodMk hc3).comp Computability.computableInPolyTime_add_unary)).comp
      Computability.computableInPolyTime_eq_unary
  have hl1 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q ↦ decide (q.2 = 4 * Computability.clauseLit1Var q.1.1 (q.1.2 - 4 * q.1.1.numVars) +
        (if Computability.clauseLit1Pol q.1.1 (q.1.2 - 4 * q.1.1.numVars) then 2 else 1))) :=
    (hv.prodMk ((h4v1.prodMk (Computability.ComputableInPolyTime.ite hp1 hc2 hc1)).comp
      Computability.computableInPolyTime_add_unary)).comp
      Computability.computableInPolyTime_eq_unary
  have hl2 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q ↦ decide (q.2 = 4 * Computability.clauseLit2Var q.1.1 (q.1.2 - 4 * q.1.1.numVars) +
        (if Computability.clauseLit2Pol q.1.1 (q.1.2 - 4 * q.1.1.numVars) then 2 else 1))) :=
    (hv.prodMk ((h4v2.prodMk (Computability.ComputableInPolyTime.ite hp2 hc2 hc1)).comp
      Computability.computableInPolyTime_add_unary)).comp
      Computability.computableInPolyTime_eq_unary
  have hl3 : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q ↦ decide (q.2 = 4 * Computability.clauseLit3Var q.1.1 (q.1.2 - 4 * q.1.1.numVars) +
        (if Computability.clauseLit3Pol q.1.1 (q.1.2 - 4 * q.1.1.numVars) then 2 else 1))) :=
    (hv.prodMk ((h4v3.prodMk (Computability.ComputableInPolyTime.ite hp3 hc2 hc1)).comp
      Computability.computableInPolyTime_add_unary)).comp
      Computability.computableInPolyTime_eq_unary
  have hClauseBranch := (((((hs1.or hs2).or hs3).or hl1).or hl2).or hl3)
  exact (Computability.ComputableInPolyTime.ite hCond hBoxBranch hClauseBranch).of_eq fun _ ↦ rfl

/-- The Enforcer-first reduction `threeSATToAvoiderEnforcer` is computable in polynomial time from
`Computability.encodeThreeSAT` to `Computability.encodeSetCover`. -/
theorem computableInPolyTime_threeSATToAvoiderEnforcer :
    Computability.ComputableInPolyTime Computability.encodeThreeSAT Computability.encodeSetCover
      threeSATToAvoiderEnforcer := by
  let enc1 := Computability.encodeProdList Computability.encodeThreeSAT Computability.unaryUnit
  have hn0 := Computability.computableInPolyTime_numVars_threeSAT
  have hm0 := Computability.computableInPolyTime_numClauses_threeSAT
  have h4n0 :
      Computability.ComputableInPolyTime Computability.encodeThreeSAT Computability.unaryUnit
        (fun Φ : Computability.ThreeSATInstance ↦ 4 * Φ.numVars) :=
    ((Computability.computableInPolyTime_const Computability.encodeThreeSAT
      Computability.unaryUnit 4).prodMk hn0).comp Computability.computableInPolyTime_mul_unary
  have hSets0 : Computability.ComputableInPolyTime Computability.encodeThreeSAT
      Computability.unaryUnit
      (fun Φ : Computability.ThreeSATInstance ↦ 4 * Φ.numVars + Φ.clauses.length) :=
    (h4n0.prodMk hm0).comp Computability.computableInPolyTime_add_unary
  have h4n1 : Computability.ComputableInPolyTime enc1 Computability.unaryUnit
      (fun p : Computability.ThreeSATInstance × ℕ ↦ 4 * p.1.numVars) :=
    (Computability.computableInPolyTime_fst Computability.encodeThreeSAT
      Computability.unaryUnit).comp h4n0
  have hRow := h4n1.build_bool_list computableInPolyTime_reductionEntryBool
  have hBits := hSets0.build_flatMap_bool hRow
  have hRaw := ((h4n0.prodMk hSets0).prodMk hBits)
  rcases Computability.computableInPolyTime_iff.mp hRaw with ⟨M⟩
  refine Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun Φ ↦ ?_ }⟩
  have hEnc : Computability.encodeSetCover (threeSATToAvoiderEnforcer Φ) =
      Computability.encodeProdList
        (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit)
        (id : List Bool → List Bool)
        ((4 * Φ.numVars, 4 * Φ.numVars + Φ.clauses.length),
          (List.range (4 * Φ.numVars + Φ.clauses.length)).flatMap fun j ↦
            (List.range (4 * Φ.numVars)).map fun v ↦
              reductionEntryBool ((Φ, j), v).1.1 ((Φ, j), v).1.2 ((Φ, j), v).2) := by
    rw [Computability.encodeSetCover_def]
    congr 1
    rw [Computability.setCoverBits_def,
      flatMap_finRange_eq_range_ae (threeSATToAvoiderEnforcer Φ).numSets
        (fun j ↦ (List.range (threeSATToAvoiderEnforcer Φ).numElems).map (reductionEntryBool Φ j))
        _ fun j ↦
        map_finRange_eq_range_ae (threeSATToAvoiderEnforcer Φ).numElems
          (reductionEntryBool Φ j) _ fun v ↦
          (reductionEntryBool_eq_mem Φ j v).symm,
      numSets_threeSATToAvoiderEnforcer, numElems_threeSATToAvoiderEnforcer]
  rw [hEnc]
  exact M.outputsFun Φ

/-- The Avoider-first reduction `threeSATToAvoiderEnforcerAvoiderFirst` is computable in polynomial
time from `Computability.encodeThreeSAT` to `Computability.encodeSetCover`. -/
theorem computableInPolyTime_threeSATToAvoiderEnforcerAvoiderFirst :
    Computability.ComputableInPolyTime Computability.encodeThreeSAT Computability.encodeSetCover
      threeSATToAvoiderEnforcerAvoiderFirst := by
  let enc1 := Computability.encodeProdList Computability.encodeThreeSAT Computability.unaryUnit
  let enc2 := Computability.encodeProdList enc1 Computability.unaryUnit
  have hn0 := Computability.computableInPolyTime_numVars_threeSAT
  have hm0 := Computability.computableInPolyTime_numClauses_threeSAT
  have h4n0 :
      Computability.ComputableInPolyTime Computability.encodeThreeSAT Computability.unaryUnit
        (fun Φ : Computability.ThreeSATInstance ↦ 4 * Φ.numVars) :=
    ((Computability.computableInPolyTime_const Computability.encodeThreeSAT
      Computability.unaryUnit 4).prodMk hn0).comp Computability.computableInPolyTime_mul_unary
  have hElems0 : Computability.ComputableInPolyTime Computability.encodeThreeSAT
      Computability.unaryUnit
      (fun Φ : Computability.ThreeSATInstance ↦ 4 * Φ.numVars + 1) :=
    h4n0.comp Computability.computableInPolyTime_succ_unary
  have hSets0 : Computability.ComputableInPolyTime Computability.encodeThreeSAT
      Computability.unaryUnit
      (fun Φ : Computability.ThreeSATInstance ↦ 4 * Φ.numVars + Φ.clauses.length) :=
    (h4n0.prodMk hm0).comp Computability.computableInPolyTime_add_unary
  have hElems1 : Computability.ComputableInPolyTime enc1 Computability.unaryUnit
      (fun p : Computability.ThreeSATInstance × ℕ ↦ 4 * p.1.numVars + 1) :=
    (Computability.computableInPolyTime_fst Computability.encodeThreeSAT
      Computability.unaryUnit).comp hElems0
  have h4n2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ 4 * q.1.1.numVars) :=
    ((Computability.computableInPolyTime_fst enc1 Computability.unaryUnit).comp
      (Computability.computableInPolyTime_fst Computability.encodeThreeSAT
        Computability.unaryUnit)).comp h4n0
  have hv2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ q.2) :=
    Computability.computableInPolyTime_snd enc1 Computability.unaryUnit
  have hLt4n : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦ decide (q.2 < 4 * q.1.1.numVars)) :=
    (hv2.prodMk h4n2).comp Computability.computableInPolyTime_lt_unary
  have hEntryAF : Computability.ComputableInPolyTime enc2 Computability.encodeBool
      (fun q : (Computability.ThreeSATInstance × ℕ) × ℕ ↦
        decide (q.2 < 4 * q.1.1.numVars) && reductionEntryBool q.1.1 q.1.2 q.2) :=
    hLt4n.and computableInPolyTime_reductionEntryBool
  have hRow := hElems1.build_bool_list hEntryAF
  have hBits := hSets0.build_flatMap_bool hRow
  have hRaw := ((hElems0.prodMk hSets0).prodMk hBits)
  rcases Computability.computableInPolyTime_iff.mp hRaw with ⟨M⟩
  refine Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun Φ ↦ ?_ }⟩
  have hEnc : Computability.encodeSetCover (threeSATToAvoiderEnforcerAvoiderFirst Φ) =
      Computability.encodeProdList
        (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit)
        (id : List Bool → List Bool)
        ((4 * Φ.numVars + 1, 4 * Φ.numVars + Φ.clauses.length),
          (List.range (4 * Φ.numVars + Φ.clauses.length)).flatMap fun j ↦
            (List.range (4 * (Φ, j).1.numVars + 1)).map fun v ↦
              decide (((Φ, j), v).2 < 4 * ((Φ, j), v).1.1.numVars) &&
                reductionEntryBool ((Φ, j), v).1.1 ((Φ, j), v).1.2 ((Φ, j), v).2) := by
    rw [Computability.encodeSetCover_def]
    congr 1
    rw [Computability.setCoverBits_def,
      flatMap_finRange_eq_range_ae (threeSATToAvoiderEnforcerAvoiderFirst Φ).numSets
        (fun j ↦ (List.range (threeSATToAvoiderEnforcerAvoiderFirst Φ).numElems).map fun v ↦
          decide (v < 4 * Φ.numVars) && reductionEntryBool Φ j v)
        _ fun j ↦
        map_finRange_eq_range_ae (threeSATToAvoiderEnforcerAvoiderFirst Φ).numElems
          (fun v ↦ decide (v < 4 * Φ.numVars) && reductionEntryBool Φ j v) _ fun v ↦
          (reductionEntryBoolAF_eq_mem Φ j v).symm,
      numSets_threeSATToAvoiderEnforcerAvoiderFirst,
      numElems_threeSATToAvoiderEnforcerAvoiderFirst]
  rw [hEnc]
  exact M.outputsFun Φ

end PolyTimeComputability

/-! ### Section 3: Main Theorem — NP-Hardness of Strict Avoider–Enforcer Games -/

section MainHardness

/-- Polynomial-time many-one reduction from 3-SAT (`Computability.threeSATLanguage`) to the
strict Avoider–Enforcer winning language (`strictAvoiderEnforcerLanguage avoiderFirst`) for
either starting-player convention (`avoiderFirst : Bool`). -/
theorem polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcer (avoiderFirst : Bool) :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT
      Computability.encodeSetCover Computability.threeSATLanguage
      (strictAvoiderEnforcerLanguage avoiderFirst) := by
  cases avoiderFirst
  · exact Computability.polyTimeManyOneReducible_iff.mpr
      ⟨threeSATToAvoiderEnforcer, computableInPolyTime_threeSATToAvoiderEnforcer,
       fun Φ ↦ (avoiderWins_threeSATToAvoiderEnforcer_iff Φ).symm⟩
  · exact Computability.polyTimeManyOneReducible_iff.mpr
      ⟨threeSATToAvoiderEnforcerAvoiderFirst,
       computableInPolyTime_threeSATToAvoiderEnforcerAvoiderFirst,
       fun Φ ↦ (avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable Φ).symm⟩

/-- Polynomial-time many-one reduction from 3-SAT (`Computability.threeSATLanguage`) to the
strict Avoider–Enforcer winning language restricted to instances with losing sets of cardinality at
most `6` (`strictAvoiderEnforcerBoundedLanguage avoiderFirst 6`). -/
theorem polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcerBounded_six (avoiderFirst : Bool) :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT
      Computability.encodeSetCover Computability.threeSATLanguage
      (strictAvoiderEnforcerBoundedLanguage avoiderFirst 6) := by
  cases avoiderFirst
  · exact Computability.polyTimeManyOneReducible_iff.mpr
      ⟨threeSATToAvoiderEnforcer, computableInPolyTime_threeSATToAvoiderEnforcer, fun Φ ↦ by
        rw [mem_strictAvoiderEnforcerBoundedLanguage_iff, Computability.mem_threeSATLanguage_iff,
          avoiderWins_threeSATToAvoiderEnforcer_iff]
        exact ⟨fun hSat ↦ ⟨card_sets_threeSATToAvoiderEnforcer_le_six Φ, hSat⟩,
          fun ⟨_, hSat⟩ ↦ hSat⟩⟩
  · exact Computability.polyTimeManyOneReducible_iff.mpr
      ⟨threeSATToAvoiderEnforcerAvoiderFirst,
       computableInPolyTime_threeSATToAvoiderEnforcerAvoiderFirst, fun Φ ↦ by
        rw [mem_strictAvoiderEnforcerBoundedLanguage_iff, Computability.mem_threeSATLanguage_iff,
          avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable]
        exact ⟨fun hSat ↦ ⟨card_sets_threeSATToAvoiderEnforcerAvoiderFirst_le_six Φ, hSat⟩,
          fun ⟨_, hSat⟩ ↦ hSat⟩⟩

/-- **Main Theorem**: deciding whether Avoider has a winning strategy in a
strict Avoider–Enforcer positional game is $\mathrm{NP}$-hard (for either starting player
`avoiderFirst : Bool`). -/
theorem strictAvoiderEnforcerLanguage_isNPHard (avoiderFirst : Bool) :
    Computability.IsNPHard Computability.encodeSetCover
      (strictAvoiderEnforcerLanguage avoiderFirst) :=
  Computability.IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcer avoiderFirst)

/-- **Bounded-Edge Strengthening (`\label{thm:strict}`, Section 1 remark)**: deciding whether
Avoider has a winning strategy in a strict Avoider–Enforcer positional game remains
$\mathrm{NP}$-hard even when every losing set has cardinality at most `6`. -/
theorem strictAvoiderEnforcerBoundedLanguage_six_isNPHard (avoiderFirst : Bool) :
    Computability.IsNPHard Computability.encodeSetCover
      (strictAvoiderEnforcerBoundedLanguage avoiderFirst 6) :=
  Computability.IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_strictAvoiderEnforcerBounded_six avoiderFirst)

/-- Concrete non-vacuity separation witness for
`strictAvoiderEnforcerBoundedLanguage avoiderFirst 6` (and hence
`strictAvoiderEnforcerLanguage avoiderFirst`): both yes- and no-instances exist via the reduction
applied to `Computability.satWitnessThreeSAT` and `Computability.unsatWitnessThreeSAT`. -/
theorem exists_mem_and_not_mem_strictAvoiderEnforcerLanguage (avoiderFirst : Bool) :
    ∃ H₁ H₂ : Computability.SetCoverInstance,
      H₁ ∈ strictAvoiderEnforcerBoundedLanguage avoiderFirst 6 ∧
      H₂ ∉ strictAvoiderEnforcerBoundedLanguage avoiderFirst 6 := by
  cases avoiderFirst
  · exact ⟨threeSATToAvoiderEnforcer Computability.satWitnessThreeSAT,
      threeSATToAvoiderEnforcer Computability.unsatWitnessThreeSAT,
      ⟨card_sets_threeSATToAvoiderEnforcer_le_six _,
       (avoiderWins_threeSATToAvoiderEnforcer_iff _).mpr Computability.satWitnessThreeSAT_mem⟩,
      fun ⟨_, hWin⟩ ↦ Computability.unsatWitnessThreeSAT_not_mem
        ((avoiderWins_threeSATToAvoiderEnforcer_iff _).mp hWin)⟩
  · exact ⟨threeSATToAvoiderEnforcerAvoiderFirst Computability.satWitnessThreeSAT,
      threeSATToAvoiderEnforcerAvoiderFirst Computability.unsatWitnessThreeSAT,
      ⟨card_sets_threeSATToAvoiderEnforcerAvoiderFirst_le_six _,
       (avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable _).mpr
         Computability.satWitnessThreeSAT_mem⟩,
      fun ⟨_, hWin⟩ ↦ Computability.unsatWitnessThreeSAT_not_mem
        ((avoiderWins_threeSATToAvoiderEnforcerAvoiderFirst_iff_isSatisfiable _).mp hWin)⟩

end MainHardness

end Papers.arxiv_2208_06687
