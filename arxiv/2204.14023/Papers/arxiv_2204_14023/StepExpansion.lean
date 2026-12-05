module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Step-Pair Expansion and Even-Up Reduction Between $2_0$-Dyck Paths and Classical Dyck Words

This module develops the two-for-one up-step expansion (`U ↦ UU`, `D ↦ D`) and inverse even-up
reduction between $2_0$-Dyck paths whose down-steps all have even endpoint height and classical
`DyckWord`s, together with marked-step index transport, inside `namespace Papers.arxiv_2204_14023`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_14023.expandStep`, `Papers.arxiv_2204_14023.expandSteps`,
  `Papers.arxiv_2204_14023.reduceEvenSteps`: step-pair expansion and inverse reduction.
- `Papers.arxiv_2204_14023.IsEvenUpList`, `Papers.arxiv_2204_14023.isEvenUpList_iff`:
  inductive predicate for step lists built from `[.U, .U]` and `[.D]` blocks and its parity
  characterization via prefix `.U`-counts before `.D`-steps.
- `Papers.arxiv_2204_14023.ofEvenUpList`, `Papers.arxiv_2204_14023.expandStepsEquiv`:
  equivalence between classical `DyckWord`s of semilength $m$ and even-up $2_0$-Dyck step lists.
- `Papers.arxiv_2204_14023.expandedStepIdx`: strictly monotone transport of a marked step index
  from a classical `DyckWord` to its expanded step list (`U` mapped to its second `.U`, `D` to
  `.D`).

## Source correspondence

- `modk.tex` (lines 758–763, 818–826, 980–983, and 1183–1186):
  `expandStep`, `expandSteps`, `reduceEvenSteps`, `IsEvenUpList`, `isEvenUpList_iff`,
  `ofEvenUpList`, `expandStepsEquiv`, `expandedStepIdx`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_14023

/-- Expand a single `DyckStep` by doubling `.U` to `[.U, .U]` and keeping `.D` as `[.D]`. -/
def expandStep : DyckStep → List DyckStep
  | .U => [.U, .U]
  | .D => [.D]

/-- Definitional characterization of `expandStep`. -/
theorem expandStep_def (s : DyckStep) :
    expandStep s = match s with | .U => [.U, .U] | .D => [.D] := by rfl

/-- Expanding an up-step `.U` yields `[.U, .U]`. -/
@[simp, grind =]
theorem expandStep_U : expandStep .U = [.U, .U] := by rfl

/-- Expanding a down-step `.D` yields `[.D]`. -/
@[simp, grind =]
theorem expandStep_D : expandStep .D = [.D] := by rfl

/-- Expand a list of `DyckStep`s by replacing every `.U` with `.U, .U` and keeping `.D` fixed. -/
def expandSteps (l : List DyckStep) : List DyckStep :=
  l.flatMap expandStep

/-- Definitional unfolding of `expandSteps`. -/
theorem expandSteps_def (l : List DyckStep) : expandSteps l = l.flatMap expandStep := by rfl

/-- Expanding the empty step list yields `[]`. -/
@[simp, grind =]
theorem expandSteps_nil : expandSteps [] = [] := by rfl

/-- Expanding `.U :: l` prepends two `.U` steps to `expandSteps l`. -/
@[simp, grind =]
theorem expandSteps_cons_U (l : List DyckStep) :
    expandSteps (.U :: l) = .U :: .U :: expandSteps l := by rfl

/-- Expanding `.D :: l` prepends `.D` to `expandSteps l`. -/
@[simp, grind =]
theorem expandSteps_cons_D (l : List DyckStep) :
    expandSteps (.D :: l) = .D :: expandSteps l := by rfl

/-- `expandSteps` commutes with list concatenation. -/
@[simp, grind =]
theorem expandSteps_append (l₁ l₂ : List DyckStep) :
    expandSteps (l₁ ++ l₂) = expandSteps l₁ ++ expandSteps l₂ := by
  exact List.flatMap_append

/-- Reduce pairs of consecutive `.U` steps to a single `.U` step while preserving `.D` steps. -/
def reduceEvenSteps : List DyckStep → List DyckStep
  | .U :: .U :: rest => .U :: reduceEvenSteps rest
  | .D :: rest => .D :: reduceEvenSteps rest
  | _ => []

/-- Definitional characterization of `reduceEvenSteps`. -/
theorem reduceEvenSteps_def (l : List DyckStep) :
    reduceEvenSteps l = match l with
      | .U :: .U :: rest => .U :: reduceEvenSteps rest
      | .D :: rest => .D :: reduceEvenSteps rest
      | _ => [] := by
  cases l with
  | nil => rfl
  | cons s rest =>
    cases s with
    | D => rfl
    | U =>
      cases rest with
      | nil => rfl
      | cons s' _ => cases s' <;> rfl

/-- Reducing the empty step list yields `[]`. -/
@[simp, grind =]
theorem reduceEvenSteps_nil : reduceEvenSteps [] = [] := by rfl

/-- Reducing `.U :: .U :: rest` prepends a single `.U` to `reduceEvenSteps rest`. -/
@[simp, grind =]
theorem reduceEvenSteps_U_U_cons (rest : List DyckStep) :
    reduceEvenSteps (.U :: .U :: rest) = .U :: reduceEvenSteps rest := by rfl

/-- Reducing `.D :: rest` prepends `.D` to `reduceEvenSteps rest`. -/
@[simp, grind =]
theorem reduceEvenSteps_D_cons (rest : List DyckStep) :
    reduceEvenSteps (.D :: rest) = .D :: reduceEvenSteps rest := by rfl

/-- Predicate characterizing `List DyckStep` words built by concatenating `[.U, .U]` and `[.D]`
blocks (equivalently, step lists in which every maximal run of `.U` steps has even length). -/
def IsEvenUpList : List DyckStep → Prop
  | [] => True
  | .U :: .U :: rest => IsEvenUpList rest
  | .D :: rest => IsEvenUpList rest
  | _ => False

/-- Definitional characterization of `IsEvenUpList`. -/
theorem isEvenUpList_def (l : List DyckStep) :
    IsEvenUpList l ↔ match l with
      | [] => True
      | .U :: .U :: rest => IsEvenUpList rest
      | .D :: rest => IsEvenUpList rest
      | _ => False := by
  cases l with
  | nil => rfl
  | cons s rest =>
    cases s with
    | D => rfl
    | U =>
      cases rest with
      | nil => rfl
      | cons s' _ => cases s' <;> rfl

/-- The empty step list satisfies `IsEvenUpList`. -/
@[simp]
theorem isEvenUpList_nil : IsEvenUpList [] := by trivial

/-- Prepending `.U, .U` preserves `IsEvenUpList`. -/
@[simp, grind =]
theorem isEvenUpList_U_U_cons {rest : List DyckStep} :
    IsEvenUpList (.U :: .U :: rest) ↔ IsEvenUpList rest := by rfl

/-- Prepending `.D` preserves `IsEvenUpList`. -/
@[simp, grind =]
theorem isEvenUpList_D_cons {rest : List DyckStep} :
    IsEvenUpList (.D :: rest) ↔ IsEvenUpList rest := by rfl

/-- A singleton `[.U]` does not satisfy `IsEvenUpList`. -/
@[simp]
theorem not_isEvenUpList_singleton_U : ¬ IsEvenUpList [.U] := by exact id

/-- A step list beginning with `.U :: .D` does not satisfy `IsEvenUpList`. -/
@[simp]
theorem not_isEvenUpList_U_D_cons (rest : List DyckStep) :
    ¬ IsEvenUpList (.U :: .D :: rest) := by exact id

/-- Computable decidability of `IsEvenUpList`. -/
instance instDecidablePredIsEvenUpList : DecidablePred IsEvenUpList
  | [] => isTrue isEvenUpList_nil
  | [.U] => isFalse not_isEvenUpList_singleton_U
  | .U :: .D :: rest => isFalse (not_isEvenUpList_U_D_cons rest)
  | .U :: .U :: rest =>
    @decidable_of_iff _ _ isEvenUpList_U_U_cons.symm (instDecidablePredIsEvenUpList rest)
  | .D :: rest =>
    @decidable_of_iff _ _ isEvenUpList_D_cons.symm (instDecidablePredIsEvenUpList rest)

/-- Reducing an expanded step list recovers the original step list. -/
@[simp, grind =]
theorem reduceEvenSteps_expandSteps (l : List DyckStep) :
    reduceEvenSteps (expandSteps l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih]

/-- Every expanded step list satisfies `IsEvenUpList`. -/
@[simp]
theorem isEvenUpList_expandSteps (l : List DyckStep) : IsEvenUpList (expandSteps l) := by
  induction l with
  | nil => trivial
  | cons s l ih => cases s <;> exact ih

/-- Expanding the reduction of an `IsEvenUpList` recovers the original list. -/
theorem expandSteps_reduceEvenSteps {l : List DyckStep} (hl : IsEvenUpList l) :
    expandSteps (reduceEvenSteps l) = l := by
  match l with
  | [] => rfl
  | [.U] => nomatch hl
  | .U :: .D :: _ => nomatch hl
  | .U :: .U :: rest =>
    have ih := expandSteps_reduceEvenSteps (l := rest) hl
    simp [ih]
  | .D :: rest =>
    have ih := expandSteps_reduceEvenSteps (l := rest) hl
    simp [ih]

/-- `IsEvenUpList l` holds if and only if `l` lies in the image of `expandSteps`. -/
theorem isEvenUpList_iff_exists_expandSteps {l : List DyckStep} :
    IsEvenUpList l ↔ ∃ l', expandSteps l' = l :=
  ⟨fun hl ↦ ⟨reduceEvenSteps l, expandSteps_reduceEvenSteps hl⟩,
    fun ⟨l', hl'⟩ ↦ hl' ▸ isEvenUpList_expandSteps l'⟩

/-- Concatenation of `IsEvenUpList` step lists preserves `IsEvenUpList`. -/
theorem isEvenUpList_append {l₁ l₂ : List DyckStep}
    (h₁ : IsEvenUpList l₁) (h₂ : IsEvenUpList l₂) : IsEvenUpList (l₁ ++ l₂) := by
  rw [← expandSteps_reduceEvenSteps h₁, ← expandSteps_reduceEvenSteps h₂, ← expandSteps_append]
  exact isEvenUpList_expandSteps _

/-- `reduceEvenSteps` distributes over `++` whenever the left factor satisfies `IsEvenUpList`. -/
theorem reduceEvenSteps_append {l₁ : List DyckStep} (h₁ : IsEvenUpList l₁) (l₂ : List DyckStep) :
    reduceEvenSteps (l₁ ++ l₂) = reduceEvenSteps l₁ ++ reduceEvenSteps l₂ := by
  match l₁ with
  | [] => rfl
  | [.U] => nomatch h₁
  | .U :: .D :: _ => nomatch h₁
  | .U :: .U :: rest =>
    have ih := reduceEvenSteps_append (l₁ := rest) h₁ l₂
    simp [ih]
  | .D :: rest =>
    have ih := reduceEvenSteps_append (l₁ := rest) h₁ l₂
    simp [ih]

private lemma even_add_two {n : ℕ} : Even (n + 2) ↔ Even n := by
  simp [Nat.even_iff]

/-- Parity characterization of `IsEvenUpList`: a step list is built from `[.U, .U]` and `[.D]`
blocks if and only if its total `.U`-count is even and every `.D`-step is preceded by an even
number of `.U`-steps. -/
theorem isEvenUpList_iff {l : List DyckStep} :
    IsEvenUpList l ↔
      Even (l.count .U) ∧ ∀ i (hi : i < l.length), l[i]'hi = .D → Even ((l.take i).count .U) := by
  match l with
  | [] => simp
  | [.U] => simp
  | .U :: .D :: rest =>
    simp only [not_isEvenUpList_U_D_cons, false_iff]
    rintro ⟨_, hD⟩
    have h1 := hD 1 (by simp) rfl
    simp at h1
  | .D :: rest =>
    rw [isEvenUpList_D_cons, isEvenUpList_iff]
    refine and_congr (by simp) ⟨fun h i hi hDi ↦ ?_, fun h j hj hDj ↦ ?_⟩
    · cases i with
      | zero => simp
      | succ j => simpa using h j (Nat.lt_of_succ_lt_succ hi) hDi
    · simpa using h (j + 1) (Nat.succ_lt_succ hj) hDj
  | .U :: .U :: rest =>
    rw [isEvenUpList_U_U_cons, isEvenUpList_iff]
    have hcount : ((.U :: .U :: rest : List DyckStep).count .U) = rest.count .U + 2 := by
      simp [Nat.add_assoc]
    refine and_congr (by rw [hcount, even_add_two]) ⟨fun h i hi hDi ↦ ?_, fun h j hj hDj ↦ ?_⟩
    · match i with
      | 0 => cases hDi
      | 1 => cases hDi
      | j + 2 =>
        have htake : (((.U :: .U :: rest : List DyckStep).take (j + 2)).count .U) =
            (rest.take j).count .U + 2 := by
          simp [Nat.add_assoc]
        rw [htake, even_add_two]
        exact h j (by simpa using hi) hDi
    · have h2 := h (j + 2) (by simpa using hj) hDj
      have htake : (((.U :: .U :: rest : List DyckStep).take (j + 2)).count .U) =
          (rest.take j).count .U + 2 := by
        simp [Nat.add_assoc]
      rwa [htake, even_add_two] at h2

/-- Expanding a step list doubles its `.U`-count. -/
@[simp, grind =]
theorem count_U_expandSteps (l : List DyckStep) :
    (expandSteps l).count .U = 2 * l.count .U := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s
    · simp only [expandSteps_cons_U, List.count_cons_self, ih]
      omega
    · simp [ih]

/-- Expanding a step list preserves its `.D`-count. -/
@[simp, grind =]
theorem count_D_expandSteps (l : List DyckStep) :
    (expandSteps l).count .D = l.count .D := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih]

/-- The length of `expandSteps l` equals `l.length + l.count .U`. -/
@[simp, grind =]
theorem length_expandSteps (l : List DyckStep) :
    (expandSteps l).length = l.length + l.count .U := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s
    · simp only [expandSteps_cons_U, List.length_cons, List.count_cons_self, ih]
      omega
    · simp only [expandSteps_cons_D, List.length_cons, ih]
      have hcnt : (DyckStep.D :: l).count DyckStep.U = l.count DyckStep.U := by simp
      rw [hcnt]
      omega

/-- Twice the `.U`-count of `reduceEvenSteps l` equals `l.count .U` when `IsEvenUpList l`. -/
theorem two_mul_count_U_reduceEvenSteps {l : List DyckStep} (hl : IsEvenUpList l) :
    2 * (reduceEvenSteps l).count .U = l.count .U := by
  have h := count_U_expandSteps (reduceEvenSteps l)
  rw [expandSteps_reduceEvenSteps hl] at h
  exact h.symm

/-- Reducing an `IsEvenUpList` halves its `.U`-count. -/
theorem count_U_reduceEvenSteps {l : List DyckStep} (hl : IsEvenUpList l) :
    (reduceEvenSteps l).count .U = l.count .U / 2 := by
  have h := two_mul_count_U_reduceEvenSteps hl
  omega

/-- Reducing an `IsEvenUpList` preserves its `.D`-count. -/
theorem count_D_reduceEvenSteps {l : List DyckStep} (hl : IsEvenUpList l) :
    (reduceEvenSteps l).count .D = l.count .D := by
  have h := count_D_expandSteps (reduceEvenSteps l)
  rw [expandSteps_reduceEvenSteps hl] at h
  exact h.symm

private lemma take_expandSteps_cases (p : List DyckStep) :
    ∀ k : ℕ, (∃ j, (expandSteps p).take k = expandSteps (p.take j)) ∨
      ∃ j, (expandSteps p).take k = expandSteps (p.take j) ++ [.U] := by
  induction p with
  | nil =>
    intro k
    exact Or.inl ⟨0, by simp⟩
  | cons s p ih =>
    cases s with
    | D =>
      intro k
      cases k with
      | zero => exact Or.inl ⟨0, rfl⟩
      | succ k' =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨j + 1, by simp [hj]⟩
        · exact Or.inr ⟨j + 1, by simp [hj]⟩
    | U =>
      intro k
      match k with
      | 0 => exact Or.inl ⟨0, rfl⟩
      | 1 => exact Or.inr ⟨0, rfl⟩
      | k' + 2 =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨j + 1, by simp [hj]⟩
        · exact Or.inr ⟨j + 1, by simp [hj]⟩

/-- Every prefix of `expandSteps w.toList` for a Dyck word `w` satisfies the `2_0`-Dyck prefix
bound `2 * count .D ≤ count .U`. -/
theorem two_mul_count_D_take_le_count_U_expandSteps (w : DyckWord) (k : ℕ) :
    2 * ((expandSteps w.toList).take k).count .D ≤ ((expandSteps w.toList).take k).count .U := by
  rcases take_expandSteps_cases w.toList k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj, count_D_expandSteps, count_U_expandSteps]
    exact Nat.mul_le_mul_left 2 (w.count_D_le_count_U j)
  · rw [hj]
    have hD : (expandSteps (w.toList.take j) ++ [DyckStep.U]).count DyckStep.D =
        (w.toList.take j).count .D := by
      simp
    have hU : (expandSteps (w.toList.take j) ++ [DyckStep.U]).count DyckStep.U =
        2 * (w.toList.take j).count .U + 1 := by
      simp
    rw [hD, hU]
    have hle := w.count_D_le_count_U j
    omega

/-- Construct a classical `DyckWord` by applying `reduceEvenSteps` to an even-up step list `l`
satisfying `l.count .U = 2 * l.count .D` and the `2_0`-Dyck prefix bound. -/
def ofEvenUpList (l : List DyckStep) (hbal : l.count .U = 2 * l.count .D)
    (hpre : ∀ k ≤ l.length, 2 * (l.take k).count .D ≤ (l.take k).count .U)
    (heven : IsEvenUpList l) : DyckWord where
  toList := reduceEvenSteps l
  count_U_eq_count_D := by
    have hU := two_mul_count_U_reduceEvenSteps heven
    have hD := count_D_reduceEvenSteps heven
    omega
  count_D_le_count_U i := by
    set p := reduceEvenSteps l
    have hexp : expandSteps p = l := expandSteps_reduceEvenSteps heven
    have hsplit : l = expandSteps (p.take i) ++ expandSteps (p.drop i) := by
      rw [← expandSteps_append, List.take_append_drop, hexp]
    let k := (expandSteps (p.take i)).length
    have hk : k ≤ l.length := by
      rw [hsplit, List.length_append]
      exact Nat.le_add_right _ _
    have htake : l.take k = expandSteps (p.take i) := by
      rw [hsplit]
      exact List.take_left
    have hbound := hpre k hk
    rw [htake, count_D_expandSteps, count_U_expandSteps] at hbound
    omega

/-- Underlying step list of `ofEvenUpList`. -/
@[simp, grind =]
theorem toList_ofEvenUpList (l : List DyckStep) (hbal : l.count .U = 2 * l.count .D)
    (hpre : ∀ k ≤ l.length, 2 * (l.take k).count .D ≤ (l.take k).count .U)
    (heven : IsEvenUpList l) :
    (ofEvenUpList l hbal hpre heven).toList = reduceEvenSteps l := by rfl

/-- Semilength of `ofEvenUpList`. -/
@[simp, grind =]
theorem semilength_ofEvenUpList (l : List DyckStep) (hbal : l.count .U = 2 * l.count .D)
    (hpre : ∀ k ≤ l.length, 2 * (l.take k).count .D ≤ (l.take k).count .U)
    (heven : IsEvenUpList l) :
    (ofEvenUpList l hbal hpre heven).semilength = l.count .D := by
  rw [DyckWord.semilength_eq_count_D, toList_ofEvenUpList, count_D_reduceEvenSteps heven]

/-- Equivalence between classical Dyck words of semilength `m` and even-up `2_0`-Dyck step lists
with `2 * m` up-steps and `m` down-steps. -/
def expandStepsEquiv (m : ℕ) :
    {w : DyckWord // w.semilength = m} ≃
      {l : List DyckStep // l.count .U = 2 * m ∧ l.count .D = m ∧
        (∀ k ≤ l.length, 2 * (l.take k).count .D ≤ (l.take k).count .U) ∧ IsEvenUpList l} where
  toFun w :=
    ⟨expandSteps w.1.toList,
      by rw [count_U_expandSteps, ← DyckWord.semilength, w.2],
      by rw [count_D_expandSteps, ← DyckWord.semilength_eq_count_D, w.2],
      fun k _ ↦ two_mul_count_D_take_le_count_U_expandSteps w.1 k,
      isEvenUpList_expandSteps w.1.toList⟩
  invFun l :=
    ⟨ofEvenUpList l.1 (by rw [l.2.1, l.2.2.1]) l.2.2.2.1 l.2.2.2.2,
      by rw [semilength_ofEvenUpList, l.2.2.1]⟩
  left_inv w := by
    ext1
    apply DyckWord.ext
    exact reduceEvenSteps_expandSteps w.1.toList
  right_inv l := by
    ext1
    exact expandSteps_reduceEvenSteps l.2.2.2.2

/-- Definitional characterization of the forward map of `expandStepsEquiv`. -/
@[simp, grind =]
theorem expandStepsEquiv_apply (m : ℕ) (w : {w : DyckWord // w.semilength = m}) :
    (expandStepsEquiv m w).1 = expandSteps w.1.toList := by rfl

/-- Definitional characterization of the inverse map of `expandStepsEquiv`. -/
@[simp, grind =]
theorem toList_expandStepsEquiv_symm_apply (m : ℕ)
    (l : {l : List DyckStep // l.count .U = 2 * m ∧ l.count .D = m ∧
      (∀ k ≤ l.length, 2 * (l.take k).count .D ≤ (l.take k).count .U) ∧ IsEvenUpList l}) :
    ((expandStepsEquiv m).symm l).1.toList = reduceEvenSteps l.1 := by rfl

private lemma expandSteps_split_at (l : List DyckStep) (s : Fin l.length) :
    expandSteps l =
      expandSteps (l.take s.val) ++ expandStep l[s] ++ expandSteps (l.drop (s.val + 1)) := by
  have hl : l = l.take s.val ++ [l[s]] ++ l.drop (s.val + 1) := by
    conv_lhs => rw [← List.take_append_drop s.val l, List.drop_eq_getElem_cons s.isLt]
    simp
  conv_lhs => rw [hl]
  rw [expandSteps_append, expandSteps_append]
  congr 2
  rcases DyckStep.dichotomy l[s] with h | h <;> simp [h, expandSteps, expandStep]

/-- Transport a step index `s` of a classical Dyck word `w` to the corresponding step index of
`expandSteps w.toList`, mapping an up-step `.U` to the second `.U` of its expanded pair and a
down-step `.D` to itself. -/
def expandedStepIdx (w : DyckWord) (s : Fin w.toList.length) :
    Fin (expandSteps w.toList).length :=
  ⟨(w.toList.take s.val).count .U + s.val + if w.toList[s] = .U then 1 else 0, by
    have hsplit := expandSteps_split_at w.toList s
    have hlen_take : (expandSteps (w.toList.take s.val)).length =
        s.val + (w.toList.take s.val).count .U := by
      rw [length_expandSteps, List.length_take_of_le s.isLt.le]
    rw [hsplit, List.length_append, List.length_append, hlen_take]
    rcases DyckStep.dichotomy w.toList[s] with h | h
    · have hlen : (expandStep w.toList[s]).length = 2 := by rw [h]; rfl
      rw [hlen]
      simp only [h, ↓reduceIte]
      omega
    · have hlen : (expandStep w.toList[s]).length = 1 := by rw [h]; rfl
      rw [hlen]
      simp only [h, reduceCtorEq, ↓reduceIte]
      omega⟩

/-- Definitional unfolding of `expandedStepIdx`. -/
theorem expandedStepIdx_def (w : DyckWord) (s : Fin w.toList.length) :
    (expandedStepIdx w s).val =
      (w.toList.take s.val).count .U + s.val + if w.toList[s] = .U then 1 else 0 := by rfl

/-- Coordinate value of `expandedStepIdx`. -/
@[grind =]
theorem val_expandedStepIdx (w : DyckWord) (s : Fin w.toList.length) :
    (expandedStepIdx w s).val =
      (w.toList.take s.val).count .U + s.val + if w.toList[s] = .U then 1 else 0 := by rfl

/-- The step of `expandSteps w.toList` at `expandedStepIdx w s` equals `w.toList[s]`. -/
@[simp, grind =]
theorem getElem_expandSteps_expandedStepIdx (w : DyckWord) (s : Fin w.toList.length) :
    (expandSteps w.toList)[(expandedStepIdx w s).val] = w.toList[s] := by
  have hsplit := expandSteps_split_at w.toList s
  have hlen_take : (expandSteps (w.toList.take s.val)).length =
       (w.toList.take s.val).count .U + s.val := by
    rw [length_expandSteps, List.length_take_of_le s.isLt.le, Nat.add_comm]
  set k := (expandedStepIdx w s).val
  have hk_def : k = (expandSteps (w.toList.take s.val)).length +
      if w.toList[s] = .U then 1 else 0 := by
    rw [hlen_take, ← val_expandedStepIdx]
  have hget : (expandSteps w.toList)[k]? = some w.toList[s] := by
    rw [hsplit, List.append_assoc, hk_def]
    rcases DyckStep.dichotomy w.toList[s] with h | h <;> simp [h, expandStep]
  exact Option.some.inj (by rwa [List.getElem?_eq_getElem (expandedStepIdx w s).isLt] at hget)

/-- The endpoint `(expandedStepIdx w s).val + 1` in `expandSteps w.toList` equals the length of
`expandSteps (w.toList.take (s.val + 1))`. -/
theorem add_one_val_expandedStepIdx (w : DyckWord) (s : Fin w.toList.length) :
    (expandedStepIdx w s).val + 1 = (expandSteps (w.toList.take (s.val + 1))).length := by
  have htake : w.toList.take (s.val + 1) = w.toList.take s.val ++ [w.toList[s]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem s.isLt, Option.toList_some]
    rfl
  rw [val_expandedStepIdx, htake, expandSteps_append, List.length_append, length_expandSteps,
    List.length_take_of_le s.isLt.le]
  rcases DyckStep.dichotomy w.toList[s] with h | h
  · have hlen : (expandSteps [w.toList[s]]).length = 2 := by rw [h]; rfl
    rw [hlen]
    simp only [h, ↓reduceIte]
    omega
  · have hlen : (expandSteps [w.toList[s]]).length = 1 := by rw [h]; rfl
    rw [hlen]
    simp only [h, reduceCtorEq, ↓reduceIte]
    omega

private lemma take_length_expandSteps_take (l : List DyckStep) (m : ℕ) :
    (expandSteps l).take (expandSteps (l.take m)).length = expandSteps (l.take m) := by
  have hsplit : expandSteps l = expandSteps (l.take m) ++ expandSteps (l.drop m) := by
    rw [← expandSteps_append, List.take_append_drop]
  rw [hsplit]
  exact List.take_left

private lemma drop_length_expandSteps_take (l : List DyckStep) (m : ℕ) :
    (expandSteps l).drop (expandSteps (l.take m)).length = expandSteps (l.drop m) := by
  have hsplit : expandSteps l = expandSteps (l.take m) ++ expandSteps (l.drop m) := by
    rw [← expandSteps_append, List.take_append_drop]
  rw [hsplit]
  exact List.drop_left

/-- Taking the prefix up to `(expandedStepIdx w s).val + 1` in `expandSteps w.toList` yields
`expandSteps (w.toList.take (s.val + 1))`. -/
theorem take_succ_val_expandedStepIdx (w : DyckWord) (s : Fin w.toList.length) :
    (expandSteps w.toList).take ((expandedStepIdx w s).val + 1) =
      expandSteps (w.toList.take (s.val + 1)) := by
  rw [add_one_val_expandedStepIdx, take_length_expandSteps_take]

/-- Dropping the prefix up to `(expandedStepIdx w s).val + 1` in `expandSteps w.toList` yields
`expandSteps (w.toList.drop (s.val + 1))`. -/
theorem drop_succ_val_expandedStepIdx (w : DyckWord) (s : Fin w.toList.length) :
    (expandSteps w.toList).drop ((expandedStepIdx w s).val + 1) =
      expandSteps (w.toList.drop (s.val + 1)) := by
  rw [add_one_val_expandedStepIdx, drop_length_expandSteps_take]

/-- When `w.toList[s] = .D`, taking the prefix strictly before `expandedStepIdx w s` in
`expandSteps w.toList` yields `expandSteps (w.toList.take s.val)`. -/
theorem take_val_expandedStepIdx_of_getElem_eq_D (w : DyckWord) (s : Fin w.toList.length)
    (hD : w.toList[s] = .D) :
    (expandSteps w.toList).take (expandedStepIdx w s).val =
      expandSteps (w.toList.take s.val) := by
  have hval : (expandedStepIdx w s).val = (expandSteps (w.toList.take s.val)).length := by
    rw [val_expandedStepIdx, hD, length_expandSteps, List.length_take_of_le s.isLt.le]
    simp [Nat.add_comm]
  rw [hval, take_length_expandSteps_take]

/-- `expandedStepIdx w` is strictly monotone. -/
theorem strictMono_expandedStepIdx (w : DyckWord) : StrictMono (expandedStepIdx w) := by
  intro s₁ s₂ hs
  rw [Fin.lt_def] at hs ⊢
  have h1 := add_one_val_expandedStepIdx w s₁
  have h2 := add_one_val_expandedStepIdx w s₂
  have hsub : w.toList.take (s₂.val + 1) =
      w.toList.take (s₁.val + 1) ++
        (w.toList.drop (s₁.val + 1)).take (s₂.val - s₁.val) := by
    have happ := List.take_append_drop (s₁.val + 1) (w.toList.take (s₂.val + 1))
    rw [List.take_take, min_eq_left (by omega), List.drop_take,
      show s₂.val + 1 - (s₁.val + 1) = s₂.val - s₁.val by omega] at happ
    exact happ.symm
  have hpos : 0 < (expandSteps ((w.toList.drop (s₁.val + 1)).take (s₂.val - s₁.val))).length := by
    rw [length_expandSteps, List.length_take, List.length_drop]
    have h2lt := s₂.isLt
    omega
  have hlen : (expandSteps (w.toList.take (s₁.val + 1))).length <
      (expandSteps (w.toList.take (s₂.val + 1))).length := by
    rw [hsub, expandSteps_append, List.length_append]
    omega
  omega

/-- Order-embedding property of `expandedStepIdx`. -/
@[simp, grind =]
theorem expandedStepIdx_le_expandedStepIdx {w : DyckWord} {s₁ s₂ : Fin w.toList.length} :
    expandedStepIdx w s₁ ≤ expandedStepIdx w s₂ ↔ s₁ ≤ s₂ :=
  (strictMono_expandedStepIdx w).le_iff_le

/-- Injectivity of `expandedStepIdx`. -/
theorem expandedStepIdx_injective (w : DyckWord) : Function.Injective (expandedStepIdx w) :=
  (strictMono_expandedStepIdx w).injective

end Papers.arxiv_2204_14023
