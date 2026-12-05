module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwing Hei Li, "Formalizing May's Theorem",
   arXiv:2210.05342, https://arxiv.org/abs/2210.05342. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05342.OnlyIfDirection
public import Papers.arxiv_2210_05342.CslibBridge

/-!
# Main Theorems and Non-Vacuity Witnesses (`arXiv:2210.05342`)

Assembles the main statements of Kwing Hei Li's "Formalizing May's Theorem" (`arXiv:2210.05342`):
`mays_thm` (Section 3, `main.tex:139`) and its pointwise counterpart `mays_thm2` (Section 6.4,
`main.tex:337`), directly combining the Section 4 ("if" direction) and Section 5 ("only if"
direction) proofs, together with non-vacuity and three-axiom independence witnesses on the
concrete three-voter electorate `Fin 3`.

## Main results

* `Papers.arxiv_2210_05342.mays_thm`: `IsAnonymous scf ∧ IsNeutral scf ∧ IsMonotone scf ↔
  scf = majorityElection` (`main.tex`, Section 3).
* `Papers.arxiv_2210_05342.mays_thm2`: pointwise formulation avoiding function extensionality on
  the social choice function (`main.tex`, Section 6.4).
* `majorityElection_fin3_nonvacuous`: concrete three-voter non-vacuity witness showing all three
  hypotheses hold jointly and all three election outcomes are attained.
* `exists_not_isAnonymous_of_isNeutral_and_isMonotone`,
  `exists_not_isNeutral_of_isAnonymous_and_isMonotone`,
  `exists_not_isMonotone_of_isAnonymous_and_isNeutral`: axiom-independence witnesses on `Fin 3`
  showing that dropping any one of the three hypotheses breaks equality with `majorityElection`.
-/

public section

namespace Papers.arxiv_2210_05342

universe u

variable {V : Type u}

/-! ### Main Statements of May's Theorem -/

/-- **May's Theorem** (`main.tex`, Section 3, `mays_thm`): a social choice function on a finite
electorate is anonymous, neutral, and monotone if and only if it equals `majorityElection`. -/
theorem mays_thm [Fintype V] [DecidableEq V] (scf : SocialChoiceFunction V) :
    IsAnonymous scf ∧ IsNeutral scf ∧ IsMonotone scf ↔ scf = majorityElection :=
  ⟨fun ⟨ha, hn, hm⟩ ↦ funext (apply_eq_majorityElection ha hn hm),
    fun h ↦ h ▸ ⟨anonymous_majorityElection, neutral_majorityElection,
      monotone_majorityElection⟩⟩

/-- Pointwise formulation of **May's Theorem** (`main.tex`, Section 6.4, `mays_thm2`): avoids
function extensionality on `SocialChoiceFunction V` by stating pointwise agreement with
`majorityElection`. -/
theorem mays_thm2 [Fintype V] [DecidableEq V] (scf : SocialChoiceFunction V) :
    IsAnonymous scf ∧ IsNeutral scf ∧ IsMonotone scf ↔
      ∀ p : Preferences V, scf p = majorityElection p := by
  refine ⟨fun ⟨ha, hn, hm⟩ ↦ apply_eq_majorityElection ha hn hm, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · intro p v1 v2
    rw [h p, h (swap v1 v2 p)]
    exact anonymous_majorityElection p v1 v2
  · intro p
    rw [h p, h (flipVote p)]
    exact neutral_majorityElection p
  · intro p hp
    rw [h p] at hp
    obtain ⟨h1, h2, h3⟩ := monotone_majorityElection p hp
    exact ⟨fun v hv ↦ (h _).trans (h1 v hv),
      fun v hv ↦ (h _).trans (h2 v hv),
      fun v hv ↦ (h _).trans (h3 v hv)⟩

/-! ### Non-Vacuity and Axiom-Independence Witnesses on `Fin 3` -/

/-- Joint non-vacuity witness on the three-voter electorate `Fin 3`: `majorityElection` satisfies
anonymity, neutrality, and monotonicity simultaneously and attains all three outcomes
(`some true`, `some false`, `none`). -/
theorem majorityElection_fin3_nonvacuous :
    IsAnonymous (majorityElection (V := Fin 3)) ∧
    IsNeutral (majorityElection (V := Fin 3)) ∧
    IsMonotone (majorityElection (V := Fin 3)) ∧
    majorityElection (fun i : Fin 3 ↦ if i = 2 then some false else some true) = some true ∧
    majorityElection (fun i : Fin 3 ↦ if i = 2 then some true else some false) = some false ∧
    majorityElection (fun i : Fin 3 ↦
      if i = 0 then some true else if i = 1 then some false else none) = none :=
  ⟨anonymous_majorityElection, neutral_majorityElection, monotone_majorityElection,
    by decide, by decide, by decide⟩

/-- Signed integer score of a single vote: `+1` for `some true`, `-1` for `some false`, `0` for
`none`. -/
private def voteScore : Candidate → ℤ
  | some true => 1
  | some false => -1
  | none => 0

/-- Weighted majority rule on `Fin 3` with weights `(2, 1, 1)`. -/
private def weightedMajorityFin3 (p : Preferences (Fin 3)) : Candidate :=
  let s : ℤ := 2 * voteScore (p 0) + voteScore (p 1) + voteScore (p 2)
  if 0 < s then some true else if s < 0 then some false else none

/-- Helper: strictly increasing any voter's `voteScore` in a nonnegative-score profile yields
`weightedMajorityFin3 = some true`. -/
private theorem weightedMajorityFin3_update_pos {p : Preferences (Fin 3)} {v : Fin 3}
    {c : Candidate}
    (hge : 0 ≤ 2 * voteScore (p 0) + voteScore (p 1) + voteScore (p 2))
    (hinc : voteScore (p v) < voteScore c) :
    weightedMajorityFin3 (update v c p) = some true := by
  have hpos : 0 < 2 * voteScore (update v c p 0) + voteScore (update v c p 1) +
      voteScore (update v c p 2) := by
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv with rfl | rfl | rfl
    · rw [update_same, update_of_ne (by decide), update_of_ne (by decide)]
      omega
    · rw [update_of_ne (by decide), update_same, update_of_ne (by decide)]
      omega
    · rw [update_of_ne (by decide), update_of_ne (by decide), update_same]
      omega
  simp only [weightedMajorityFin3, hpos, ↓reduceIte]

/-- Dropping `IsAnonymous` breaks May's theorem: weighted majority `(2, 1, 1)` on `Fin 3` is
neutral and monotone, yet neither anonymous nor equal to `majorityElection`. -/
theorem exists_not_isAnonymous_of_isNeutral_and_isMonotone :
    ∃ scf : SocialChoiceFunction (Fin 3),
      IsNeutral scf ∧ IsMonotone scf ∧ ¬ IsAnonymous scf ∧ scf ≠ majorityElection := by
  refine ⟨weightedMajorityFin3, ?_, ?_, ?_, ?_⟩
  · intro p
    have hneg : ∀ c : Candidate, voteScore (flip c) = -voteScore c := by
      intro c; cases c with
      | none => rfl
      | some b => cases b <;> rfl
    simp only [weightedMajorityFin3, flipVote_apply, hneg]
    split_ifs <;> simp <;> omega
  · intro p hp
    have hge : 0 ≤ 2 * voteScore (p 0) + voteScore (p 1) + voteScore (p 2) := by
      simp only [weightedMajorityFin3] at hp
      split_ifs at hp <;> first | omega | cases hp.resolve_left (by simp)
    exact ⟨fun v hv ↦ weightedMajorityFin3_update_pos hge (by rw [hv]; decide),
      fun v hv ↦ weightedMajorityFin3_update_pos hge (by rw [hv]; decide),
      fun v hv ↦ weightedMajorityFin3_update_pos hge (by rw [hv]; decide)⟩
  · intro ha
    let p : Preferences (Fin 3) := fun i ↦ if i = 0 then some true else some false
    have h := ha p 0 1
    have hp : weightedMajorityFin3 p = none := by decide
    have hsw : weightedMajorityFin3 (swap 0 1 p) = some false := by decide
    rw [hp, hsw] at h
    cases h
  · intro heq
    let p : Preferences (Fin 3) := fun i ↦ if i = 0 then some true else some false
    have h := congrFun heq p
    have h1 : weightedMajorityFin3 p = none := by decide
    have h2 : majorityElection p = some false := by decide
    rw [h1, h2] at h
    cases h

/-- Tie-breaking majority rule favoring candidate `x` (`some true`) on ties. -/
private def tieToTrueMajority (p : Preferences (Fin 3)) : Candidate :=
  if count isSomeFalse p ≤ count isSomeTrue p then some true else some false

/-- Dropping `IsNeutral` breaks May's theorem: tie-breaking towards `some true` on `Fin 3` is
anonymous and monotone, yet neither neutral nor equal to `majorityElection`. -/
theorem exists_not_isNeutral_of_isAnonymous_and_isMonotone :
    ∃ scf : SocialChoiceFunction (Fin 3),
      IsAnonymous scf ∧ IsMonotone scf ∧ ¬ IsNeutral scf ∧ scf ≠ majorityElection := by
  refine ⟨tieToTrueMajority, ?_, ?_, ?_, ?_⟩
  · intro p v1 v2
    simp only [tieToTrueMajority, count_swap]
  · intro p hp
    have hle : count isSomeFalse p ≤ count isSomeTrue p := by
      simp only [tieToTrueMajority] at hp
      split_ifs at hp with h
      · exact h
      · rcases hp with h' | h' <;> cases h'
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hf := count_update_eq isSomeFalse p v none
      have ht := count_update_eq isSomeTrue p v none
      rw [hv] at hf ht
      simp only [isSomeFalse_some, Bool.not_false, ↓reduceIte, isSomeFalse_none,
        isSomeTrue_some, isSomeTrue_none, Bool.false_eq_true] at hf ht
      have h' : count isSomeFalse (update v none p) ≤ count isSomeTrue (update v none p) := by
        omega
      simp only [tieToTrueMajority, h', ↓reduceIte]
    · intro v hv
      have hf := count_update_eq isSomeFalse p v (some true)
      have ht := count_update_eq isSomeTrue p v (some true)
      rw [hv] at hf ht
      simp only [isSomeFalse_some, Bool.not_false, Bool.not_true, ↓reduceIte,
        isSomeTrue_some, Bool.false_eq_true] at hf ht
      have h' : count isSomeFalse (update v (some true) p) ≤
          count isSomeTrue (update v (some true) p) := by
        omega
      simp only [tieToTrueMajority, h', ↓reduceIte]
    · intro v hv
      have hf := count_update_eq isSomeFalse p v (some true)
      have ht := count_update_eq isSomeTrue p v (some true)
      rw [hv] at hf ht
      simp only [isSomeFalse_none, isSomeFalse_some, Bool.not_true,
        isSomeTrue_none, isSomeTrue_some, ↓reduceIte, Bool.false_eq_true] at hf ht
      have h' : count isSomeFalse (update v (some true) p) ≤
          count isSomeTrue (update v (some true) p) := by
        omega
      simp only [tieToTrueMajority, h', ↓reduceIte]
  · intro hn
    have h := hn (fun _ : Fin 3 ↦ none)
    have h1 : tieToTrueMajority (fun _ : Fin 3 ↦ none) = some true := by decide
    have h2 : flipVote (fun _ : Fin 3 ↦ none) = (fun _ : Fin 3 ↦ none) := rfl
    rw [h2, h1] at h
    cases h
  · intro heq
    have h := congrFun heq (fun _ : Fin 3 ↦ none)
    have h1 : tieToTrueMajority (fun _ : Fin 3 ↦ none) = some true := by decide
    have h2 : majorityElection (fun _ : Fin 3 ↦ none) = none := by decide
    rw [h1, h2] at h
    cases h

/-- Dropping `IsMonotone` breaks May's theorem: the constant tie function on `Fin 3` is anonymous
and neutral, yet neither monotone nor equal to `majorityElection`. -/
theorem exists_not_isMonotone_of_isAnonymous_and_isNeutral :
    ∃ scf : SocialChoiceFunction (Fin 3),
      IsAnonymous scf ∧ IsNeutral scf ∧ ¬ IsMonotone scf ∧ scf ≠ majorityElection := by
  refine ⟨fun _ ↦ none, fun _ _ _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro hm
    have h := (hm (fun _ : Fin 3 ↦ none) (Or.inr rfl)).2.2 0 rfl
    cases h
  · intro heq
    have h := congrFun heq (fun _ : Fin 3 ↦ some true)
    have h2 : majorityElection (fun _ : Fin 3 ↦ some true) = some true := by decide
    rw [h2] at h
    cases h

end Papers.arxiv_2210_05342
