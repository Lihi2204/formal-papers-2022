module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Krebs, Howard Straubing, "Regular
   languages defined by first-order formulas without quantifier alternation", arXiv:2208.10480,
   https://arxiv.org/abs/2208.10480. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for First-Order Word Logic with Numerical Predicates

This module formalizes the foundational definitions from Sections 1 and 2 of Andreas Krebs and
Howard Straubing, *Regular languages defined by first-order formulas without quantifier
alternation* (`arXiv:2208.10480`).

## Main definitions

* `Papers.arxiv_2208_10480.tagWord`, `Papers.arxiv_2208_10480.IsValidStructure`,
  `Papers.arxiv_2208_10480.validStructureLang`: encodings of words together with variable
  assignments as words over `A × Finset (Fin d)`.
* `Papers.arxiv_2208_10480.NumPred`, `Papers.arxiv_2208_10480.NumPred.toLanguage`,
  `Papers.arxiv_2208_10480.NumPred.IsRegular`: `d`-ary numerical predicates and regular numerical
  predicates.
* `Papers.arxiv_2208_10480.FOFormula`: first-order formulas over words with letter predicates
  `a(x)` and arbitrary numerical predicates `N(x_{i₁}, ..., x_{i_r})`.
* `Papers.arxiv_2208_10480.FOLang`, `Papers.arxiv_2208_10480.SigmaLang`,
  `Papers.arxiv_2208_10480.PiLang`, `Papers.arxiv_2208_10480.BSigmaLang`: the language classes
  `FO[P]`, `Σ_k[P]`, `Π_k[P]`, and `BΣ_k[P]` over a class `P` of numerical predicates.
* `Papers.arxiv_2208_10480.CentralConjecture`: Conjecture 1.

## Main results

* `Papers.arxiv_2208_10480.isNumericalLanguage_iff_exists_numPred`: equivalence between
  single-letter-change invariance for valid `d`-structures and intrinsic numerical predicates.
* `Papers.arxiv_2208_10480.FOFormula.IsQF.realize_congr`: quantifier-free formulas depend only
  on the word length, the variable positions, and the letters at those positions.
* `Papers.arxiv_2208_10480.mem_piLang_iff_compl_mem_sigmaLang`: complementation duality between
  `Π_k[P]` and `Σ_k[P]` for all `k ≥ 1`.
* `Papers.arxiv_2208_10480.pi_conjecture_of_sigma_conjecture`: the complementation remark in
  Section 1.2 (`main.tex:93`).
-/

public section

namespace Papers.arxiv_2208_10480

universe u

/-! ### Extended words (`V`-structures) and numerical predicates -/

/-- The `d`-structure `w(i₁, ..., i_d)` over `A × Finset (Fin d)` obtained by tagging each
position `p` of `w` with the finite set of variable indices assigned to `p`. -/
def tagWord {A : Type u} {d : ℕ} (w : List A) (pos : Fin d → Fin w.length) :
    List (A × Finset (Fin d)) :=
  List.ofFn fun i : Fin w.length ↦ (w[i], Finset.univ.filter fun j : Fin d ↦ pos j = i)

@[simp]
theorem length_tagWord {A : Type u} {d : ℕ} (w : List A) (pos : Fin d → Fin w.length) :
    (tagWord w pos).length = w.length := by
  simp [tagWord]

@[simp]
theorem map_fst_tagWord {A : Type u} {d : ℕ} (w : List A) (pos : Fin d → Fin w.length) :
    (tagWord w pos).map Prod.fst = w := by
  apply List.ext_getElem
  · simp [tagWord]
  · intro i h₁ h₂
    simp [tagWord]

/-- Characterizes the `i`-th entry of `tagWord w pos`. -/
theorem getElem_tagWord {A : Type u} {d : ℕ} (w : List A) (pos : Fin d → Fin w.length)
    (i : ℕ) (hi : i < (tagWord w pos).length) :
    (tagWord w pos)[i] =
      (w[i]'(by simpa using hi), Finset.univ.filter fun j : Fin d ↦ (pos j : ℕ) = i) := by
  simp only [tagWord, List.getElem_ofFn, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  ext j
  simp [Fin.ext_iff]

/-- In `tagWord w pos`, variable `j` appears at position `i` iff `pos j = i`. -/
theorem mem_snd_getElem_tagWord_iff {A : Type u} {d : ℕ} (w : List A)
    (pos : Fin d → Fin w.length) (i : Fin (tagWord w pos).length) (j : Fin d) :
    j ∈ ((tagWord w pos)[i]).2 ↔ (pos j).cast (length_tagWord w pos).symm = i := by
  have h := getElem_tagWord w pos i.val i.isLt
  have h2 : ((tagWord w pos)[i]).2 = Finset.univ.filter fun j : Fin d ↦ (pos j : ℕ) = i.val := by
    exact congrArg Prod.snd h
  rw [h2]
  simp [Fin.ext_iff]

/-- A word over `A × Finset (Fin d)` is a valid `{x₁, ..., x_d}`-structure over `A` if every
variable index `j : Fin d` appears in the tag set of a unique position. -/
def IsValidStructure {A : Type u} {d : ℕ} (u : List (A × Finset (Fin d))) : Prop :=
  ∃ pos : Fin d → Fin u.length, ∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i

/-- The language of all valid `{x₁, ..., x_d}`-structures over `A`. -/
def validStructureLang (A : Type u) (d : ℕ) : Language (A × Finset (Fin d)) :=
  {u | IsValidStructure u}

/-- Membership in `validStructureLang A d`. -/
@[simp]
theorem mem_validStructureLang {A : Type u} {d : ℕ} {u : List (A × Finset (Fin d))} :
    u ∈ validStructureLang A d ↔ IsValidStructure u :=
  Iff.rfl

/-- Characterization of `IsValidStructure u` by existence of a unique position map. -/
theorem isValidStructure_iff {A : Type u} {d : ℕ} {u : List (A × Finset (Fin d))} :
    IsValidStructure u ↔
      ∃ pos : Fin d → Fin u.length, ∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i :=
  Iff.rfl

/-- Every `tagWord w pos` is a valid `d`-structure. -/
theorem isValidStructure_tagWord {A : Type u} {d : ℕ} (w : List A) (pos : Fin d → Fin w.length) :
    IsValidStructure (tagWord w pos) :=
  ⟨fun j ↦ (pos j).cast (length_tagWord w pos).symm,
    fun i j ↦ mem_snd_getElem_tagWord_iff w pos i j⟩

/-- Any valid `d`-structure equals `tagWord (u.map Prod.fst) pos` for its unique assignment. -/
theorem eq_tagWord_of_marks {A : Type u} {d : ℕ} {u : List (A × Finset (Fin d))}
    {pos : Fin d → Fin u.length} (hpos : ∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i) :
    u = tagWord (u.map Prod.fst) (fun j ↦ (pos j).cast (List.length_map _).symm) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [getElem_tagWord]
    refine Prod.ext (by simp) ?_
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
    have := hpos ⟨i, h₁⟩ j
    simpa [Fin.ext_iff] using this

/-- The marked position assignment of a valid `d`-structure is unique. -/
theorem marks_unique {A : Type u} {d : ℕ} {u : List (A × Finset (Fin d))}
    {pos₁ pos₂ : Fin d → Fin u.length}
    (h₁ : ∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos₁ j = i)
    (h₂ : ∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos₂ j = i) :
    pos₁ = pos₂ := by
  funext j
  exact ((h₂ (pos₁ j) j).mp ((h₁ (pos₁ j) j).mpr rfl)).symm

/-- `u` is a valid `d`-structure iff it is of the form `tagWord w pos`. -/
theorem isValidStructure_iff_exists_tagWord {A : Type u} {d : ℕ}
    {u : List (A × Finset (Fin d))} :
    IsValidStructure u ↔ ∃ (w : List A) (pos : Fin d → Fin w.length), u = tagWord w pos := by
  constructor
  · rintro ⟨pos, hpos⟩
    exact ⟨u.map Prod.fst, fun j ↦ (pos j).cast (List.length_map _).symm,
      eq_tagWord_of_marks hpos⟩
  · rintro ⟨w, pos, rfl⟩
    exact isValidStructure_tagWord w pos

/-- A `d`-ary numerical predicate depends only on the word length `n` and the `d`-tuple of
positions `pos : Fin d → Fin n`. -/
abbrev NumPred (d : ℕ) : Type := (n : ℕ) → (Fin d → Fin n) → Prop

/-- Transporting a numerical predicate along an equality of lengths. -/
theorem NumPred.cast_iff {d n m : ℕ} (N : NumPred d) (h : n = m) (pos : Fin d → Fin n) :
    N m (fun j ↦ (pos j).cast h) ↔ N n pos := by
  subst h
  rfl

/-- The set of valid `{x₁, ..., x_d}`-structures over `A` satisfying a `d`-ary numerical
predicate `N`. -/
def NumPred.toLanguage (A : Type u) {d : ℕ} (N : NumPred d) : Language (A × Finset (Fin d)) :=
  {u | ∃ pos : Fin d → Fin u.length,
    (∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i) ∧ N u.length pos}

/-- Membership in `N.toLanguage A`. -/
theorem NumPred.mem_toLanguage_iff {A : Type u} {d : ℕ} {N : NumPred d}
    {u : List (A × Finset (Fin d))} :
    u ∈ N.toLanguage A ↔
      ∃ pos : Fin d → Fin u.length,
        (∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i) ∧ N u.length pos :=
  Iff.rfl

/-- Membership of `tagWord w pos` in `N.toLanguage A`. -/
@[simp]
theorem NumPred.tagWord_mem_toLanguage {A : Type u} {d : ℕ} {N : NumPred d}
    (w : List A) (pos : Fin d → Fin w.length) :
    tagWord w pos ∈ N.toLanguage A ↔ N w.length pos := by
  constructor
  · rintro ⟨pos', hpos', hN⟩
    have heq : pos' = fun j ↦ (pos j).cast (length_tagWord w pos).symm :=
      marks_unique hpos' (fun i j ↦ mem_snd_getElem_tagWord_iff w pos i j)
    subst heq
    exact (N.cast_iff (length_tagWord w pos).symm pos).mp hN
  · intro hN
    exact ⟨fun j ↦ (pos j).cast (length_tagWord w pos).symm,
      fun i j ↦ mem_snd_getElem_tagWord_iff w pos i j,
      (N.cast_iff (length_tagWord w pos).symm pos).mpr hN⟩

/-- Every word in `N.toLanguage A` is a valid `d`-structure. -/
theorem NumPred.toLanguage_le_validStructureLang {A : Type u} {d : ℕ} (N : NumPred d) :
    N.toLanguage A ≤ validStructureLang A d := by
  rintro u ⟨pos, hpos, _⟩
  exact ⟨pos, hpos⟩

/-- A `d`-ary numerical predicate `N` is regular over `A` when its language of valid
`d`-structures over `A × Finset (Fin d)` is a regular language (Section 2, `main.tex:133`). -/
def NumPred.IsRegular (A : Type u) {d : ℕ} (N : NumPred d) : Prop :=
  (N.toLanguage A).IsRegular

/-- Characterization of `NumPred.IsRegular`. -/
theorem NumPred.isRegular_iff {A : Type u} {d : ℕ} {N : NumPred d} :
    N.IsRegular A ↔ (N.toLanguage A).IsRegular :=
  Iff.rfl

/-- A language `S` of extended words over `A × Finset (Fin d)` is a numerical predicate in the
sense of Section 2 (`main.tex:128`) if every element of `S` is a valid `d`-structure and `S` is
invariant under changing a single letter of the underlying word. -/
def IsNumericalLanguage {A : Type u} {d : ℕ} (S : Language (A × Finset (Fin d))) : Prop :=
  S ≤ validStructureLang A d ∧
    ∀ (w : List A) (pos : Fin d → Fin w.length) (k : ℕ) (a : A),
      tagWord w pos ∈ S →
      tagWord (w.set k a) (fun j ↦ (pos j).cast (List.length_set ..).symm) ∈ S

/-- Any two words of the same length can be transformed into one another by finitely many
single-letter updates, so `IsNumericalLanguage` implies full invariance under changing letters. -/
private theorem tagWord_mem_of_length_eq {A : Type u} {d : ℕ}
    {S : Language (A × Finset (Fin d))} (hS : IsNumericalLanguage S) :
    ∀ {w v : List A} (h : w.length = v.length) (pos : Fin d → Fin w.length),
      tagWord w pos ∈ S → tagWord v (fun j ↦ (pos j).cast h) ∈ S := by
  intro w v h pos hw
  have step : ∀ (m : ℕ), m ≤ w.length →
      ∀ (u : List A) (hu : u.length = w.length),
        (∀ i (hi : i < w.length), m ≤ i → u[i]'(hu.symm ▸ hi) = w[i]) →
        tagWord u (fun j ↦ (pos j).cast hu.symm) ∈ S := by
    intro m
    induction m with
    | zero =>
      intro _ u hu heq
      have huw : u = w := List.ext_getElem hu fun i h₁ h₂ ↦ heq i h₂ (Nat.zero_le i)
      subst huw
      exact hw
    | succ m ih =>
      intro hm u hu heq
      have hm_lt : m < w.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      let u' := u.set m w[m]
      have hu' : u'.length = w.length := by simp [u', hu]
      have hmem' : tagWord u' (fun j ↦ (pos j).cast hu'.symm) ∈ S := by
        apply ih (Nat.le_of_succ_le hm) u' hu'
        intro i hi hmi
        by_cases him : i = m
        · subst him
          simp [u']
        · have hgt : m + 1 ≤ i := by omega
          simp only [u', List.getElem_set_ne (Ne.symm him)]
          exact heq i hi hgt
      have hset : u'.set m (u[m]'(hu.symm ▸ hm_lt)) = u := by
        apply List.ext_getElem
        · simp [u']
        · intro i h₁ h₂
          by_cases him : i = m
          · subst him
            simp [u']
          · simp [u']
      have hstep := hS.2 u' (fun j ↦ (pos j).cast hu'.symm) m
        (u[m]'(hu.symm ▸ hm_lt)) hmem'
      have htag :
          tagWord (u'.set m (u[m]'(hu.symm ▸ hm_lt)))
            (fun j ↦ ((pos j).cast hu'.symm).cast (List.length_set ..).symm) =
          tagWord u (fun j ↦ (pos j).cast hu.symm) := by
        apply List.ext_getElem
        · simp [hset]
        · intro i h₁ h₂
          rw [getElem_tagWord, getElem_tagWord]
          refine Prod.ext ?_ ?_
          · simp [hset]
          · ext j
            simp
      rwa [htag] at hstep
  have hmem := step w.length le_rfl v h.symm (fun i hi hle ↦ (Nat.not_lt.mpr hle hi).elim)
  simpa using hmem

/-- A language of extended words is a numerical predicate in the sense of single-letter-change
invariance (`main.tex:128`) if and only if it is `N.toLanguage A` for some intrinsic numerical
predicate `N : NumPred d` (`main.tex:131`). -/
theorem isNumericalLanguage_iff_exists_numPred {A : Type u} {d : ℕ}
    {S : Language (A × Finset (Fin d))} :
    IsNumericalLanguage S ↔ ∃ N : NumPred d, S = N.toLanguage A := by
  constructor
  · intro hS
    refine ⟨fun n pos ↦ ∃ (w : List A) (hw : w.length = n),
      tagWord w (fun j ↦ (pos j).cast hw.symm) ∈ S, ?_⟩
    ext u
    constructor
    · intro hu
      obtain ⟨w, pos, hwu⟩ := isValidStructure_iff_exists_tagWord.mp (hS.1 hu)
      subst hwu
      rw [NumPred.tagWord_mem_toLanguage]
      exact ⟨w, rfl, hu⟩
    · intro hu
      obtain ⟨w, pos, hwu⟩ :=
        isValidStructure_iff_exists_tagWord.mp (NumPred.toLanguage_le_validStructureLang _ hu)
      subst hwu
      rw [NumPred.tagWord_mem_toLanguage] at hu
      obtain ⟨v, hv, hmem⟩ := hu
      have hmv := tagWord_mem_of_length_eq hS hv (fun j ↦ (pos j).cast hv.symm) hmem
      simpa using hmv
  · rintro ⟨N, rfl⟩
    refine ⟨N.toLanguage_le_validStructureLang, fun w pos k a hmem ↦ ?_⟩
    rw [NumPred.tagWord_mem_toLanguage] at hmem ⊢
    exact (N.cast_iff (List.length_set ..).symm pos).mpr hmem

/-- A class of numerical predicates (indexed by arity `r : ℕ`). -/
abbrev PredClass : Type := (r : ℕ) → Set (NumPred r)

/-- The class `𝒩` of all numerical predicates. -/
def allNumPreds : PredClass := fun _ ↦ Set.univ

/-- The class `Reg` of all regular numerical predicates over `A`. -/
def regNumPreds (A : Type u) : PredClass := fun _ ↦ {N | N.IsRegular A}

@[simp]
theorem mem_allNumPreds {r : ℕ} (N : NumPred r) : N ∈ allNumPreds r :=
  Set.mem_univ N

@[simp]
theorem mem_regNumPreds {A : Type u} {r : ℕ} {N : NumPred r} :
    N ∈ regNumPreds A r ↔ N.IsRegular A :=
  Iff.rfl

/-! ### First-order logic over words with numerical predicates -/

/-- First-order formulas over words in `A*` with `d` free position variables (`Fin d`).
Atomic formulas are letter predicates `a(x)` (`letter a x`) and `r`-ary numerical predicates
`N(x_{i₁}, ..., x_{i_r})` (`num N vars`). -/
inductive FOFormula (A : Type u) : ℕ → Type u
  | letter {d : ℕ} (a : A) (x : Fin d) : FOFormula A d
  | num {d r : ℕ} (N : NumPred r) (vars : Fin r → Fin d) : FOFormula A d
  | falsum {d : ℕ} : FOFormula A d
  | imp {d : ℕ} (φ ψ : FOFormula A d) : FOFormula A d
  | ex {d : ℕ} (φ : FOFormula A (d + 1)) : FOFormula A d

namespace FOFormula

variable {A : Type u}

/-- Negation `¬ φ`. -/
def not {d : ℕ} (φ : FOFormula A d) : FOFormula A d := .imp φ .falsum

/-- Truth `⊤`. -/
def verum {d : ℕ} : FOFormula A d := not .falsum

/-- Disjunction `φ ∨ ψ`. -/
def or {d : ℕ} (φ ψ : FOFormula A d) : FOFormula A d := .imp (not φ) ψ

/-- Conjunction `φ ∧ ψ`. -/
def and {d : ℕ} (φ ψ : FOFormula A d) : FOFormula A d := not (.imp φ (not ψ))

/-- Universal quantifier `∀ x, φ`. -/
def all {d : ℕ} (φ : FOFormula A (d + 1)) : FOFormula A d := not (.ex (not φ))

/-- Finite conjunction over a list of formulas. -/
def conj {d : ℕ} : List (FOFormula A d) → FOFormula A d
  | [] => verum
  | φ :: l => and φ (conj l)

/-- Finite disjunction over a list of formulas. -/
def disj {d : ℕ} : List (FOFormula A d) → FOFormula A d
  | [] => .falsum
  | φ :: l => or φ (disj l)

/-- The letter-tuple conjunction `a(x) := ⋀_{j=1}^d a_j(x_j)` (`main.tex:121`). -/
def letterTuple {d : ℕ} (a : Fin d → A) : FOFormula A d :=
  conj (List.ofFn fun j : Fin d ↦ .letter (a j) j)

/-- Existential quantifier block `∃ x_{d+1} ... x_{d+m}, φ`. -/
def exBlock {d : ℕ} : (m : ℕ) → FOFormula A (d + m) → FOFormula A d
  | 0, φ => φ
  | m + 1, φ => exBlock m (.ex φ)

/-- Universal quantifier block `∀ x_{d+1} ... x_{d+m}, φ`. -/
def allBlock {d : ℕ} : (m : ℕ) → FOFormula A (d + m) → FOFormula A d
  | 0, φ => φ
  | m + 1, φ => allBlock m (all φ)

/-- Existential closure `∃ x₁ ... x_d, φ` producing a sentence (`d = 0`). -/
def closeEx : {d : ℕ} → FOFormula A d → FOFormula A 0
  | 0, φ => φ
  | _ + 1, φ => closeEx (.ex φ)

/-- Universal closure `∀ x₁ ... x_d, φ` producing a sentence (`d = 0`). -/
def closeAll : {d : ℕ} → FOFormula A d → FOFormula A 0
  | 0, φ => φ
  | _ + 1, φ => closeAll (all φ)

/-- Lift a variable renaming `f : Fin d → Fin d'` across one bound variable. -/
def liftRename {d d' : ℕ} (f : Fin d → Fin d') : Fin (d + 1) → Fin (d' + 1) :=
  Fin.lastCases (Fin.last d') fun j ↦ (f j).castSucc

@[simp]
theorem liftRename_last {d d' : ℕ} (f : Fin d → Fin d') :
    liftRename f (Fin.last d) = Fin.last d' := by
  simp [liftRename]

@[simp]
theorem liftRename_castSucc {d d' : ℕ} (f : Fin d → Fin d') (j : Fin d) :
    liftRename f j.castSucc = (f j).castSucc := by
  simp [liftRename]

/-- Rename free variables along `f : Fin d → Fin d'`. -/
def rename {d d' : ℕ} (f : Fin d → Fin d') : FOFormula A d → FOFormula A d'
  | .letter a x => .letter a (f x)
  | .num N vars => .num N (f ∘ vars)
  | .falsum => .falsum
  | .imp φ ψ => .imp (φ.rename f) (ψ.rename f)
  | .ex φ => .ex (φ.rename (liftRename f))

/-- Satisfaction `w(pos) ⊨ φ` of a first-order formula `φ` with `d` free variables on a word
`w : List A` under position assignment `pos : Fin d → Fin w.length`. -/
def Realize (w : List A) : {d : ℕ} → FOFormula A d → (Fin d → Fin w.length) → Prop
  | _, .letter a x, pos => w[pos x] = a
  | _, .num N vars, pos => N w.length (pos ∘ vars)
  | _, .falsum, _ => False
  | _, .imp φ ψ, pos => φ.Realize w pos → ψ.Realize w pos
  | _, .ex φ, pos => ∃ i : Fin w.length, φ.Realize w (Fin.snoc pos i)

@[simp]
theorem realize_letter {d : ℕ} (w : List A) (a : A) (x : Fin d) (pos : Fin d → Fin w.length) :
    (FOFormula.letter a x).Realize w pos ↔ w[pos x] = a :=
  Iff.rfl

@[simp]
theorem realize_num {d r : ℕ} (w : List A) (N : NumPred r) (vars : Fin r → Fin d)
    (pos : Fin d → Fin w.length) :
    (FOFormula.num N vars).Realize w pos ↔ N w.length (pos ∘ vars) :=
  Iff.rfl

@[simp]
theorem realize_falsum {d : ℕ} (w : List A) (pos : Fin d → Fin w.length) :
    (FOFormula.falsum : FOFormula A d).Realize w pos ↔ False :=
  Iff.rfl

@[simp]
theorem realize_imp {d : ℕ} (w : List A) (φ ψ : FOFormula A d) (pos : Fin d → Fin w.length) :
    (FOFormula.imp φ ψ).Realize w pos ↔ (φ.Realize w pos → ψ.Realize w pos) :=
  Iff.rfl

@[simp]
theorem realize_ex {d : ℕ} (w : List A) (φ : FOFormula A (d + 1)) (pos : Fin d → Fin w.length) :
    (FOFormula.ex φ).Realize w pos ↔ ∃ i : Fin w.length, φ.Realize w (Fin.snoc pos i) :=
  Iff.rfl

@[simp]
theorem realize_not {d : ℕ} (w : List A) (φ : FOFormula A d) (pos : Fin d → Fin w.length) :
    φ.not.Realize w pos ↔ ¬ φ.Realize w pos :=
  Iff.rfl

@[simp]
theorem realize_verum {d : ℕ} (w : List A) (pos : Fin d → Fin w.length) :
    (FOFormula.verum : FOFormula A d).Realize w pos := by
  simp [verum, not]

@[simp]
theorem realize_or {d : ℕ} (w : List A) (φ ψ : FOFormula A d) (pos : Fin d → Fin w.length) :
    (φ.or ψ).Realize w pos ↔ φ.Realize w pos ∨ ψ.Realize w pos := by
  simp only [or, realize_imp, realize_not]
  tauto

@[simp]
theorem realize_and {d : ℕ} (w : List A) (φ ψ : FOFormula A d) (pos : Fin d → Fin w.length) :
    (φ.and ψ).Realize w pos ↔ φ.Realize w pos ∧ ψ.Realize w pos := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp]
theorem realize_all {d : ℕ} (w : List A) (φ : FOFormula A (d + 1)) (pos : Fin d → Fin w.length) :
    φ.all.Realize w pos ↔ ∀ i : Fin w.length, φ.Realize w (Fin.snoc pos i) := by
  simp [all]

@[simp]
theorem realize_conj {d : ℕ} (w : List A) (l : List (FOFormula A d))
    (pos : Fin d → Fin w.length) :
    (conj l).Realize w pos ↔ ∀ φ ∈ l, φ.Realize w pos := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp [conj, ih]

@[simp]
theorem realize_disj {d : ℕ} (w : List A) (l : List (FOFormula A d))
    (pos : Fin d → Fin w.length) :
    (disj l).Realize w pos ↔ ∃ φ ∈ l, φ.Realize w pos := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp [disj, ih]

@[simp]
theorem realize_letterTuple {d : ℕ} (w : List A) (a : Fin d → A) (pos : Fin d → Fin w.length) :
    (letterTuple a).Realize w pos ↔ ∀ j : Fin d, w[pos j] = a j := by
  simp [letterTuple]

/-- Realization of `rename f φ` substitutes `pos ∘ f` for `pos`. -/
@[simp]
theorem realize_rename {d d' : ℕ} (w : List A) (f : Fin d → Fin d') (φ : FOFormula A d)
    (pos : Fin d' → Fin w.length) :
    (φ.rename f).Realize w pos ↔ φ.Realize w (pos ∘ f) := by
  induction φ generalizing d' with
  | letter a x => rfl
  | num N vars => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | ex φ ih =>
    simp only [rename, realize_ex]
    refine exists_congr fun i ↦ ?_
    rw [ih]
    have hcomp : Fin.snoc pos i ∘ liftRename f = Fin.snoc (pos ∘ f) i := by
      funext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    rw [hcomp]

/-- `Fin.append` commutes with `Fin.snoc` on the right tuple. -/
private theorem fin_append_snoc {α : Type*} {d m : ℕ} (pos : Fin d → α) (tail : Fin m → α)
    (x : α) :
    Fin.append pos (Fin.snoc tail x) = Fin.snoc (Fin.append pos tail) x := by
  funext j
  by_cases hj : j.val < d
  · have hlt : j.val < d + m := by omega
    have hleft : j = Fin.castAdd (m + 1) ⟨j.val, hj⟩ := Fin.ext rfl
    have hcs : j = (Fin.castAdd m ⟨j.val, hj⟩).castSucc := Fin.ext rfl
    conv_lhs => rw [hleft]
    rw [Fin.append_left]
    conv_rhs => rw [hcs]
    rw [Fin.snoc_castSucc, Fin.append_left]
  · by_cases hlast : j.val = d + m
    · have hjl : j = Fin.last (d + m) := Fin.ext hlast
      have hnat : j = Fin.natAdd d (Fin.last m) := Fin.ext (by simp [hlast])
      conv_lhs => rw [hnat]
      rw [Fin.append_right, Fin.snoc_last]
      conv_rhs => rw [hjl]
      exact (Fin.snoc_last (α := fun _ ↦ α) x (Fin.append pos tail)).symm
    · have hlt : j.val - d < m := by omega
      have hnat : j = Fin.natAdd d (⟨j.val - d, hlt⟩ : Fin m).castSucc :=
        Fin.ext (by simp; omega)
      have hcs : j = (Fin.natAdd d (⟨j.val - d, hlt⟩ : Fin m)).castSucc :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [hnat]
      rw [Fin.append_right, Fin.snoc_castSucc]
      conv_rhs => rw [hcs]
      rw [Fin.snoc_castSucc, Fin.append_right]

/-- Realization of `exBlock m φ` quantifies existentially over a suffix tuple of length `m`. -/
theorem realize_exBlock {d m : ℕ} (w : List A) (φ : FOFormula A (d + m))
    (pos : Fin d → Fin w.length) :
    (φ.exBlock m).Realize w pos ↔
      ∃ tail : Fin m → Fin w.length, φ.Realize w (Fin.append pos tail) := by
  induction m with
  | zero =>
    simp only [exBlock]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      simpa [Fin.append_elim0] using h
    · rintro ⟨tail, h⟩
      have ht : tail = Fin.elim0 := Subsingleton.elim _ _
      subst ht
      simpa [Fin.append_elim0] using h
  | succ m ih =>
    simp only [exBlock, ih, realize_ex]
    constructor
    · rintro ⟨tail, i, h⟩
      exact ⟨Fin.snoc tail i, (fin_append_snoc pos tail i).symm ▸ h⟩
    · rintro ⟨tail, h⟩
      refine ⟨Fin.init tail, tail (Fin.last m), ?_⟩
      have hsnoc : Fin.snoc (Fin.init tail) (tail (Fin.last m)) = tail := Fin.snoc_init_self tail
      rwa [← fin_append_snoc, hsnoc]

/-- Realization of `allBlock m φ` quantifies universally over a suffix tuple of length `m`. -/
theorem realize_allBlock {d m : ℕ} (w : List A) (φ : FOFormula A (d + m))
    (pos : Fin d → Fin w.length) :
    (φ.allBlock m).Realize w pos ↔
      ∀ tail : Fin m → Fin w.length, φ.Realize w (Fin.append pos tail) := by
  induction m with
  | zero =>
    simp only [allBlock]
    constructor
    · intro h tail
      have ht : tail = Fin.elim0 := Subsingleton.elim _ _
      subst ht
      simpa [Fin.append_elim0] using h
    · intro h
      simpa [Fin.append_elim0] using h Fin.elim0
  | succ m ih =>
    simp only [allBlock, ih, realize_all]
    constructor
    · intro h tail
      have hsnoc : Fin.snoc (Fin.init tail) (tail (Fin.last m)) = tail := Fin.snoc_init_self tail
      rw [← hsnoc, fin_append_snoc]
      exact h (Fin.init tail) (tail (Fin.last m))
    · intro h tail i
      rw [← fin_append_snoc]
      exact h (Fin.snoc tail i)

/-- Realization of `closeEx φ` quantifies existentially over all `d` position variables. -/
theorem realize_closeEx {d : ℕ} (w : List A) (φ : FOFormula A d) :
    φ.closeEx.Realize w Fin.elim0 ↔ ∃ pos : Fin d → Fin w.length, φ.Realize w pos := by
  induction d with
  | zero =>
    simp only [closeEx]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨pos, h⟩ ↦ by rwa [Subsingleton.elim pos Fin.elim0] at h⟩
  | succ d ih =>
    simp only [closeEx, ih, realize_ex]
    constructor
    · rintro ⟨pos, i, h⟩
      exact ⟨Fin.snoc pos i, h⟩
    · rintro ⟨pos, h⟩
      exact ⟨Fin.init pos, pos (Fin.last d), by rwa [Fin.snoc_init_self]⟩

/-- Realization of `closeAll φ` quantifies universally over all `d` position variables. -/
theorem realize_closeAll {d : ℕ} (w : List A) (φ : FOFormula A d) :
    φ.closeAll.Realize w Fin.elim0 ↔ ∀ pos : Fin d → Fin w.length, φ.Realize w pos := by
  induction d with
  | zero =>
    simp only [closeAll]
    exact ⟨fun h pos ↦ by rwa [Subsingleton.elim pos Fin.elim0], fun h ↦ h Fin.elim0⟩
  | succ d ih =>
    simp only [closeAll, ih, realize_all]
    constructor
    · intro h pos
      rw [← Fin.snoc_init_self pos]
      exact h (Fin.init pos) (pos (Fin.last d))
    · intro h pos i
      exact h (Fin.snoc pos i)

/-- Transporting `Realize` along a word equality. -/
private theorem realize_cast {d : ℕ} {w v : List A} (h : w = v) (φ : FOFormula A d)
    (pos : Fin d → Fin w.length) :
    φ.Realize v (fun j ↦ (pos j).cast (congrArg List.length h)) ↔ φ.Realize w pos := by
  subst h
  rfl

/-- The language of valid `d`-structures over `A × Finset (Fin d)` satisfying `φ`. -/
def extLanguage {d : ℕ} (φ : FOFormula A d) : Language (A × Finset (Fin d)) :=
  {u | ∃ pos : Fin d → Fin u.length,
    (∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i) ∧
    φ.Realize (u.map Prod.fst) (fun j ↦ (pos j).cast (List.length_map _).symm)}

/-- Membership in `φ.extLanguage`. -/
theorem mem_extLanguage_iff {d : ℕ} {φ : FOFormula A d} {u : List (A × Finset (Fin d))} :
    u ∈ φ.extLanguage ↔
      ∃ pos : Fin d → Fin u.length,
        (∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 ↔ pos j = i) ∧
        φ.Realize (u.map Prod.fst) (fun j ↦ (pos j).cast (List.length_map _).symm) :=
  Iff.rfl

/-- Membership of `tagWord w pos` in `φ.extLanguage`. -/
@[simp]
theorem tagWord_mem_extLanguage {d : ℕ} (φ : FOFormula A d) (w : List A)
    (pos : Fin d → Fin w.length) :
    tagWord w pos ∈ φ.extLanguage ↔ φ.Realize w pos := by
  have hcast :
      (fun j ↦ ((pos j).cast (length_tagWord w pos).symm).cast (List.length_map Prod.fst).symm) =
      fun j ↦ (pos j).cast (congrArg List.length (map_fst_tagWord w pos).symm) := by
    funext j
    exact Fin.ext rfl
  constructor
  · rintro ⟨pos', hpos', hsat⟩
    have heq : pos' = fun j ↦ (pos j).cast (length_tagWord w pos).symm :=
      marks_unique hpos' (fun i j ↦ mem_snd_getElem_tagWord_iff w pos i j)
    subst heq
    rw [hcast] at hsat
    exact (realize_cast (map_fst_tagWord w pos).symm φ pos).mp hsat
  · intro hsat
    refine ⟨fun j ↦ (pos j).cast (length_tagWord w pos).symm,
      fun i j ↦ mem_snd_getElem_tagWord_iff w pos i j, ?_⟩
    rw [hcast]
    exact (realize_cast (map_fst_tagWord w pos).symm φ pos).mpr hsat

/-- Every word in `φ.extLanguage` is a valid `d`-structure. -/
theorem extLanguage_le_validStructureLang {d : ℕ} (φ : FOFormula A d) :
    φ.extLanguage ≤ validStructureLang A d := by
  rintro u ⟨pos, hpos, _⟩
  exact ⟨pos, hpos⟩

/-- The language of words in `A*` defined by a first-order sentence (`d = 0`). -/
def language (φ : FOFormula A 0) : Language A :=
  {w | φ.Realize w Fin.elim0}

@[simp]
theorem mem_language {φ : FOFormula A 0} {w : List A} :
    w ∈ φ.language ↔ φ.Realize w Fin.elim0 :=
  Iff.rfl

/-- Membership in `φ.closeEx.language` for a sentence closing `d` variables existentially. -/
theorem mem_language_closeEx {d : ℕ} (φ : FOFormula A d) (w : List A) :
    w ∈ φ.closeEx.language ↔ ∃ pos : Fin d → Fin w.length, φ.Realize w pos :=
  realize_closeEx w φ

/-- Membership in `φ.closeAll.language` for a sentence closing `d` variables universally. -/
theorem mem_language_closeAll {d : ℕ} (φ : FOFormula A d) (w : List A) :
    w ∈ φ.closeAll.language ↔ ∀ pos : Fin d → Fin w.length, φ.Realize w pos :=
  realize_closeAll w φ

/-- `φ.UsesPreds P` asserts that every numerical predicate appearing in `φ` belongs to `P`. -/
def UsesPreds (P : PredClass) : {d : ℕ} → FOFormula A d → Prop
  | _, .letter _ _ => True
  | _, .num N _ => N ∈ P _
  | _, .falsum => True
  | _, .imp φ ψ => φ.UsesPreds P ∧ ψ.UsesPreds P
  | _, .ex φ => φ.UsesPreds P

@[simp]
theorem usesPreds_letter {P : PredClass} {d : ℕ} (a : A) (x : Fin d) :
    (FOFormula.letter a x).UsesPreds P := trivial

@[simp]
theorem usesPreds_num {P : PredClass} {d r : ℕ} (N : NumPred r) (vars : Fin r → Fin d) :
    (FOFormula.num N vars : FOFormula A d).UsesPreds P ↔ N ∈ P r := Iff.rfl

@[simp]
theorem usesPreds_falsum {P : PredClass} {d : ℕ} :
    (FOFormula.falsum : FOFormula A d).UsesPreds P := trivial

@[simp]
theorem usesPreds_imp {P : PredClass} {d : ℕ} {φ ψ : FOFormula A d} :
    (FOFormula.imp φ ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := Iff.rfl

@[simp]
theorem usesPreds_ex {P : PredClass} {d : ℕ} {φ : FOFormula A (d + 1)} :
    (FOFormula.ex φ).UsesPreds P ↔ φ.UsesPreds P := Iff.rfl

/-- Monotonicity of `UsesPreds` in the predicate class. -/
theorem UsesPreds.mono {P Q : PredClass} (hPQ : ∀ r, P r ⊆ Q r) {d : ℕ} {φ : FOFormula A d}
    (hφ : φ.UsesPreds P) : φ.UsesPreds Q := by
  induction φ with
  | letter _ _ => trivial
  | num _ _ => exact hPQ _ hφ
  | falsum => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | ex _ ih => exact ih hφ

@[simp]
theorem usesPreds_allNumPreds {d : ℕ} (φ : FOFormula A d) : φ.UsesPreds allNumPreds := by
  induction φ with
  | letter _ _ => trivial
  | num _ _ => trivial
  | falsum => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ex _ ih => exact ih

@[simp]
theorem usesPreds_not {P : PredClass} {d : ℕ} {φ : FOFormula A d} :
    φ.not.UsesPreds P ↔ φ.UsesPreds P := by
  simp [not, UsesPreds]

@[simp]
theorem usesPreds_verum {P : PredClass} {d : ℕ} :
    (FOFormula.verum : FOFormula A d).UsesPreds P := by
  simp [verum, not, UsesPreds]

@[simp]
theorem usesPreds_or {P : PredClass} {d : ℕ} {φ ψ : FOFormula A d} :
    (φ.or ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := by
  simp [or]

@[simp]
theorem usesPreds_and {P : PredClass} {d : ℕ} {φ ψ : FOFormula A d} :
    (φ.and ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := by
  simp [and, UsesPreds]

@[simp]
theorem usesPreds_all {P : PredClass} {d : ℕ} {φ : FOFormula A (d + 1)} :
    φ.all.UsesPreds P ↔ φ.UsesPreds P := by
  simp [all, UsesPreds]

@[simp]
theorem usesPreds_conj {P : PredClass} {d : ℕ} {l : List (FOFormula A d)} :
    (conj l).UsesPreds P ↔ ∀ φ ∈ l, φ.UsesPreds P := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp [conj, ih]

@[simp]
theorem usesPreds_disj {P : PredClass} {d : ℕ} {l : List (FOFormula A d)} :
    (disj l).UsesPreds P ↔ ∀ φ ∈ l, φ.UsesPreds P := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp [disj, ih]

@[simp]
theorem usesPreds_letterTuple {P : PredClass} {d : ℕ} (a : Fin d → A) :
    (letterTuple a).UsesPreds P := by
  simp [letterTuple, UsesPreds]

@[simp]
theorem usesPreds_rename {P : PredClass} {d d' : ℕ} (f : Fin d → Fin d') {φ : FOFormula A d} :
    (φ.rename f).UsesPreds P ↔ φ.UsesPreds P := by
  induction φ generalizing d' with
  | letter _ _ => rfl
  | num _ _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp [rename, UsesPreds, ih₁, ih₂]
  | ex _ ih => simp [rename, UsesPreds, ih]

@[simp]
theorem usesPreds_exBlock {P : PredClass} {d m : ℕ} {φ : FOFormula A (d + m)} :
    (φ.exBlock m).UsesPreds P ↔ φ.UsesPreds P := by
  induction m with
  | zero => rfl
  | succ m ih => exact (ih (φ := .ex φ)).trans Iff.rfl

@[simp]
theorem usesPreds_allBlock {P : PredClass} {d m : ℕ} {φ : FOFormula A (d + m)} :
    (φ.allBlock m).UsesPreds P ↔ φ.UsesPreds P := by
  induction m with
  | zero => rfl
  | succ m ih => exact (ih (φ := φ.all)).trans usesPreds_all

@[simp]
theorem usesPreds_closeEx {P : PredClass} {d : ℕ} {φ : FOFormula A d} :
    φ.closeEx.UsesPreds P ↔ φ.UsesPreds P := by
  induction d with
  | zero => rfl
  | succ d ih => exact (ih (φ := .ex φ)).trans Iff.rfl

@[simp]
theorem usesPreds_closeAll {P : PredClass} {d : ℕ} {φ : FOFormula A d} :
    φ.closeAll.UsesPreds P ↔ φ.UsesPreds P := by
  induction d with
  | zero => rfl
  | succ d ih => exact (ih (φ := φ.all)).trans usesPreds_all

/-- `φ.IsQF` asserts that `φ` is quantifier-free. -/
def IsQF : {d : ℕ} → FOFormula A d → Prop
  | _, .letter _ _ => True
  | _, .num _ _ => True
  | _, .falsum => True
  | _, .imp φ ψ => φ.IsQF ∧ ψ.IsQF
  | _, .ex _ => False

@[simp]
theorem isQF_letter {d : ℕ} (a : A) (x : Fin d) : (FOFormula.letter a x).IsQF := trivial

@[simp]
theorem isQF_num {d r : ℕ} (N : NumPred r) (vars : Fin r → Fin d) :
    (FOFormula.num N vars : FOFormula A d).IsQF := trivial

@[simp]
theorem isQF_falsum {d : ℕ} : (FOFormula.falsum : FOFormula A d).IsQF := trivial

@[simp]
theorem isQF_imp {d : ℕ} {φ ψ : FOFormula A d} :
    (FOFormula.imp φ ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl

@[simp]
theorem isQF_ex {d : ℕ} {φ : FOFormula A (d + 1)} :
    (FOFormula.ex φ).IsQF ↔ False := Iff.rfl

@[simp]
theorem isQF_not {d : ℕ} {φ : FOFormula A d} : φ.not.IsQF ↔ φ.IsQF := by
  simp [not, IsQF]

@[simp]
theorem isQF_verum {d : ℕ} : (FOFormula.verum : FOFormula A d).IsQF := by
  simp [verum, not, IsQF]

@[simp]
theorem isQF_or {d : ℕ} {φ ψ : FOFormula A d} : (φ.or ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := by
  simp [or]

@[simp]
theorem isQF_and {d : ℕ} {φ ψ : FOFormula A d} : (φ.and ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := by
  simp [and, IsQF]

@[simp]
theorem isQF_conj {d : ℕ} {l : List (FOFormula A d)} :
    (conj l).IsQF ↔ ∀ φ ∈ l, φ.IsQF := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp [conj, ih]

@[simp]
theorem isQF_disj {d : ℕ} {l : List (FOFormula A d)} :
    (disj l).IsQF ↔ ∀ φ ∈ l, φ.IsQF := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp [disj, ih]

@[simp]
theorem isQF_letterTuple {d : ℕ} (a : Fin d → A) : (letterTuple a).IsQF := by
  simp [letterTuple]

@[simp]
theorem isQF_rename {d d' : ℕ} (f : Fin d → Fin d') {φ : FOFormula A d} :
    (φ.rename f).IsQF ↔ φ.IsQF := by
  induction φ generalizing d' with
  | letter _ _ => rfl
  | num _ _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp [rename, IsQF, ih₁, ih₂]
  | ex _ _ => rfl

/-- Quantifier depth of a first-order formula (used in Section 6, `main.tex:300`). -/
def quantifierDepth : {d : ℕ} → FOFormula A d → ℕ
  | _, .letter _ _ => 0
  | _, .num _ _ => 0
  | _, .falsum => 0
  | _, .imp φ ψ => max φ.quantifierDepth ψ.quantifierDepth
  | _, .ex φ => φ.quantifierDepth + 1

@[simp]
theorem quantifierDepth_letter {d : ℕ} (a : A) (x : Fin d) :
    (FOFormula.letter a x).quantifierDepth = 0 := by rfl

@[simp]
theorem quantifierDepth_num {d r : ℕ} (N : NumPred r) (vars : Fin r → Fin d) :
    (FOFormula.num N vars : FOFormula A d).quantifierDepth = 0 := by rfl

@[simp]
theorem quantifierDepth_falsum {d : ℕ} :
    (FOFormula.falsum : FOFormula A d).quantifierDepth = 0 := by rfl

@[simp]
theorem quantifierDepth_imp {d : ℕ} (φ ψ : FOFormula A d) :
    (FOFormula.imp φ ψ).quantifierDepth = max φ.quantifierDepth ψ.quantifierDepth := by rfl

@[simp]
theorem quantifierDepth_ex {d : ℕ} (φ : FOFormula A (d + 1)) :
    (FOFormula.ex φ).quantifierDepth = φ.quantifierDepth + 1 := by rfl

@[simp]
theorem quantifierDepth_not {d : ℕ} (φ : FOFormula A d) :
    φ.not.quantifierDepth = φ.quantifierDepth := by
  simp [not]

@[simp]
theorem quantifierDepth_verum {d : ℕ} :
    (FOFormula.verum : FOFormula A d).quantifierDepth = 0 := by
  simp [verum, not]

@[simp]
theorem quantifierDepth_or {d : ℕ} (φ ψ : FOFormula A d) :
    (φ.or ψ).quantifierDepth = max φ.quantifierDepth ψ.quantifierDepth := by
  simp [or]

@[simp]
theorem quantifierDepth_and {d : ℕ} (φ ψ : FOFormula A d) :
    (φ.and ψ).quantifierDepth = max φ.quantifierDepth ψ.quantifierDepth := by
  simp [and]

@[simp]
theorem quantifierDepth_all {d : ℕ} (φ : FOFormula A (d + 1)) :
    φ.all.quantifierDepth = φ.quantifierDepth + 1 := by
  simp [all]

theorem quantifierDepth_conj_le {d : ℕ} {l : List (FOFormula A d)} {t : ℕ}
    (hl : ∀ φ ∈ l, φ.quantifierDepth ≤ t) : (conj l).quantifierDepth ≤ t := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih =>
    simp only [conj, quantifierDepth_and, max_le_iff]
    exact ⟨hl φ (List.mem_cons_self ..), ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)⟩

theorem quantifierDepth_disj_le {d : ℕ} {l : List (FOFormula A d)} {t : ℕ}
    (hl : ∀ φ ∈ l, φ.quantifierDepth ≤ t) : (disj l).quantifierDepth ≤ t := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih =>
    simp only [disj, quantifierDepth_or, max_le_iff]
    exact ⟨hl φ (List.mem_cons_self ..), ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)⟩

/-- A quantifier-free formula depends only on the word length, the variable positions, and the
letters located at those positions (underlying the DNF argument in `main.tex:162-164`). -/
theorem IsQF.realize_congr {d : ℕ} {φ : FOFormula A d} (hφ : φ.IsQF)
    {v w : List A} (hlen : v.length = w.length) (pos : Fin d → Fin w.length)
    (hlet : ∀ j : Fin d, v[(pos j).cast hlen.symm] = w[pos j]) :
    φ.Realize v (fun j ↦ (pos j).cast hlen.symm) ↔ φ.Realize w pos := by
  induction φ with
  | letter a x =>
    simp only [realize_letter]
    rw [hlet x]
  | num N vars =>
    simp only [realize_num]
    exact N.cast_iff hlen.symm (pos ∘ vars)
  | falsum => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [realize_imp]
    exact imp_congr (ih₁ hφ.1 pos hlet) (ih₂ hφ.2 pos hlet)
  | ex _ => exact hφ.elim

/-- Every quantifier-free formula is equivalent to a disjunctive normal form
`⋁_{a ∈ A^d} (a(x) ∧ N_a(x))` with numerical predicates `N_a` (`main.tex:162-163`). -/
theorem IsQF.exists_dnf {d : ℕ} {φ : FOFormula A d} (hφ : φ.IsQF) :
    ∃ N : (Fin d → A) → NumPred d,
      ∀ (w : List A) (pos : Fin d → Fin w.length),
        φ.Realize w pos ↔ ∃ a : Fin d → A, (∀ j, w[pos j] = a j) ∧ N a w.length pos := by
  refine ⟨fun a n pos ↦ ∃ (v : List A) (hv : v.length = n),
      (∀ j : Fin d, v[(pos j).cast hv.symm] = a j) ∧
      φ.Realize v (fun j ↦ (pos j).cast hv.symm), fun w pos ↦ ?_⟩
  constructor
  · intro hsat
    exact ⟨fun j ↦ w[pos j], fun _ ↦ rfl, w, rfl, fun _ ↦ rfl, hsat⟩
  · rintro ⟨a, ha, v, hv, hva, hvsat⟩
    exact (hφ.realize_congr hv pos fun j ↦ (hva j).trans (ha j).symm).mp hvsat

end FOFormula

/-! ### Quantifier alternation hierarchy (`Σ_k[P]`, `Π_k[P]`, `BΣ_k[P]`) and Conjecture 1 -/

/-- Boolean closure of a formula predicate `Q` on formulas with `d` free variables. -/
inductive BoolComb {A : Type u} {d : ℕ} (Q : FOFormula A d → Prop) : FOFormula A d → Prop
  | of {φ : FOFormula A d} : Q φ → BoolComb Q φ
  | falsum : BoolComb Q .falsum
  | imp {φ ψ : FOFormula A d} : BoolComb Q φ → BoolComb Q ψ → BoolComb Q (.imp φ ψ)

namespace BoolComb

variable {A : Type u} {d : ℕ} {Q : FOFormula A d → Prop}

/-- Boolean combinations are closed under negation. -/
theorem not {φ : FOFormula A d} (h : BoolComb Q φ) : BoolComb Q φ.not :=
  .imp h .falsum

/-- Boolean combinations contain `⊤`. -/
theorem verum : BoolComb Q (.verum : FOFormula A d) :=
  .not .falsum

/-- Boolean combinations are closed under disjunction. -/
theorem or {φ ψ : FOFormula A d} (hφ : BoolComb Q φ) (hψ : BoolComb Q ψ) :
    BoolComb Q (φ.or ψ) :=
  .imp (.not hφ) hψ

/-- Boolean combinations are closed under conjunction. -/
theorem and {φ ψ : FOFormula A d} (hφ : BoolComb Q φ) (hψ : BoolComb Q ψ) :
    BoolComb Q (φ.and ψ) :=
  .not (.imp hφ (.not hψ))

/-- Boolean combinations are closed under finite conjunctions. -/
theorem conj {l : List (FOFormula A d)} (hl : ∀ φ ∈ l, BoolComb Q φ) :
    BoolComb Q (FOFormula.conj l) := by
  induction l with
  | nil => exact .verum
  | cons φ l ih =>
    exact .and (hl φ (List.mem_cons_self ..)) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))

/-- Boolean combinations are closed under finite disjunctions. -/
theorem disj {l : List (FOFormula A d)} (hl : ∀ φ ∈ l, BoolComb Q φ) :
    BoolComb Q (FOFormula.disj l) := by
  induction l with
  | nil => exact .falsum
  | cons φ l ih =>
    exact .or (hl φ (List.mem_cons_self ..)) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))

/-- Monotonicity of `BoolComb` in the base formula predicate. -/
theorem mono {Q₁ Q₂ : FOFormula A d → Prop} (hQ : ∀ φ, Q₁ φ → Q₂ φ) {φ : FOFormula A d}
    (h : BoolComb Q₁ φ) : BoolComb Q₂ φ := by
  induction h with
  | of hφ => exact .of (hQ _ hφ)
  | falsum => exact .falsum
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

/-- Boolean combinations of quantifier-free formulas are quantifier-free. -/
theorem isQF_iff {φ : FOFormula A d} : BoolComb FOFormula.IsQF φ ↔ φ.IsQF := by
  constructor
  · intro h
    induction h with
    | of hφ => exact hφ
    | falsum => exact trivial
    | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  · exact .of

end BoolComb

/-- Syntactic quantifier alternation level of a formula (`isEx = true` for `Σ_k`,
`isEx = false` for `Π_k`). At `k = 0`, both coincide with quantifier-free formulas. At `k + 1`,
`Σ_{k+1}` formulas have the form `∃ x₁ ... x_m, ψ` where `ψ` is a boolean combination of `Π_k`
formulas, and `Π_{k+1}` formulas have the form `∀ x₁ ... x_m, ψ` where `ψ` is a boolean
combination of `Σ_k` formulas (matching Section 1.2 and Section 6, `main.tex:298-300`). -/
def IsAlternationLevel {A : Type u} : Bool → ℕ → {d : ℕ} → FOFormula A d → Prop
  | _, 0, _, φ => φ.IsQF
  | true, k + 1, _, φ =>
      ∃ (m : ℕ) (ψ : FOFormula A (_ + m)),
        BoolComb (IsAlternationLevel false k) ψ ∧ φ = ψ.exBlock m
  | false, k + 1, _, φ =>
      ∃ (m : ℕ) (ψ : FOFormula A (_ + m)),
        BoolComb (IsAlternationLevel true k) ψ ∧ φ = ψ.allBlock m

/-- `IsSigma k φ` asserts that `φ` is a `Σ_k` formula. -/
abbrev IsSigma {A : Type u} (k : ℕ) {d : ℕ} (φ : FOFormula A d) : Prop :=
  IsAlternationLevel true k φ

/-- `IsPi k φ` asserts that `φ` is a `Π_k` formula. -/
abbrev IsPi {A : Type u} (k : ℕ) {d : ℕ} (φ : FOFormula A d) : Prop :=
  IsAlternationLevel false k φ

/-- Boolean closure of a class `C` of languages over `A`: languages obtained by evaluating a
propositional formula over finitely many atoms in `C`. -/
def BooleanClosure {A : Type u} (C : Set (Language A)) : Set (Language A) :=
  {L | ∃ (m : ℕ) (φ : Cslib.Logic.PL.Proposition (Fin m)) (f : Fin m → Language A),
    (∀ i, f i ∈ C) ∧ L = φ.eval f}

/-- Languages definable by first-order sentences using numerical predicates in `P` (`FO[P]`). -/
def FOLang (A : Type u) (P : PredClass) : Set (Language A) :=
  {L | ∃ φ : FOFormula A 0, φ.UsesPreds P ∧ L = φ.language}

/-- Languages definable by `Σ_k` sentences using numerical predicates in `P` (`Σ_k[P]`). -/
def SigmaLang (A : Type u) (P : PredClass) (k : ℕ) : Set (Language A) :=
  {L | ∃ φ : FOFormula A 0, IsSigma k φ ∧ φ.UsesPreds P ∧ L = φ.language}

/-- Languages definable by `Π_k` sentences using numerical predicates in `P` (`Π_k[P]`). -/
def PiLang (A : Type u) (P : PredClass) (k : ℕ) : Set (Language A) :=
  {L | ∃ φ : FOFormula A 0, IsPi k φ ∧ φ.UsesPreds P ∧ L = φ.language}

/-- Languages definable by boolean combinations of `Σ_k[P]` sentences (`BΣ_k[P]`). -/
def BSigmaLang (A : Type u) (P : PredClass) (k : ℕ) : Set (Language A) :=
  BooleanClosure (SigmaLang A P k)

/-- Membership characterization for `BooleanClosure C`. -/
theorem mem_booleanClosure_iff {A : Type u} {C : Set (Language A)} {L : Language A} :
    L ∈ BooleanClosure C ↔
      ∃ (m : ℕ) (φ : Cslib.Logic.PL.Proposition (Fin m)) (f : Fin m → Language A),
        (∀ i, f i ∈ C) ∧ L = φ.eval f :=
  Iff.rfl

/-- Membership characterization for `FOLang A P`. -/
theorem mem_foLang_iff {A : Type u} {P : PredClass} {L : Language A} :
    L ∈ FOLang A P ↔ ∃ φ : FOFormula A 0, φ.UsesPreds P ∧ L = φ.language :=
  Iff.rfl

/-- Membership characterization for `SigmaLang A P k`. -/
theorem mem_sigmaLang_iff {A : Type u} {P : PredClass} {k : ℕ} {L : Language A} :
    L ∈ SigmaLang A P k ↔ ∃ φ : FOFormula A 0, IsSigma k φ ∧ φ.UsesPreds P ∧ L = φ.language :=
  Iff.rfl

/-- Membership characterization for `PiLang A P k`. -/
theorem mem_piLang_iff {A : Type u} {P : PredClass} {k : ℕ} {L : Language A} :
    L ∈ PiLang A P k ↔ ∃ φ : FOFormula A 0, IsPi k φ ∧ φ.UsesPreds P ∧ L = φ.language :=
  Iff.rfl

/-- `BSigmaLang A P k` equals `BooleanClosure (SigmaLang A P k)`. -/
theorem bSigmaLang_eq (A : Type u) (P : PredClass) (k : ℕ) :
    BSigmaLang A P k = BooleanClosure (SigmaLang A P k) := by
  rfl

/-- Every language in `C` belongs to `BooleanClosure C`. -/
theorem subset_booleanClosure {A : Type u} {C : Set (Language A)} : C ⊆ BooleanClosure C := by
  intro L hL
  refine ⟨1, .atom 0, fun _ ↦ L, fun _ ↦ hL, ?_⟩
  rfl

/-- `BooleanClosure C` is closed under complement. -/
theorem BooleanClosure.compl {A : Type u} {C : Set (Language A)} {L : Language A}
    (hL : L ∈ BooleanClosure C) : Lᶜ ∈ BooleanClosure C := by
  obtain ⟨m, φ, f, hf, rfl⟩ := hL
  refine ⟨m, φ.neg, f, hf, ?_⟩
  simp [Cslib.Logic.PL.Proposition.eval, himp_bot]

/-- Substituting atomic variable renamings commutes with `Proposition.eval`. -/
private theorem prop_eval_subst_atom {α : Type*} [HeytingAlgebra α] {k n : ℕ}
    (g : Fin k → Fin n) (ψ : Cslib.Logic.PL.Proposition (Fin k)) (h : Fin n → α) :
    (ψ.subst (fun i ↦ .atom (g i))).eval h = ψ.eval (h ∘ g) := by
  induction ψ with
  | atom _ => rfl
  | falsum => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· ⊓ ·) ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· ⊔ ·) ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact congrArg₂ (· ⇨ ·) ih₁ ih₂

/-- `BooleanClosure C` is closed under intersection (`⊓`). -/
theorem BooleanClosure.inf {A : Type u} {C : Set (Language A)} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ BooleanClosure C) (h₂ : L₂ ∈ BooleanClosure C) : L₁ ⊓ L₂ ∈ BooleanClosure C := by
  obtain ⟨m₁, φ₁, f₁, hf₁, rfl⟩ := h₁
  obtain ⟨m₂, φ₂, f₂, hf₂, rfl⟩ := h₂
  let f : Fin (m₁ + m₂) → Language A := Fin.append f₁ f₂
  let φ₁' := φ₁.subst (fun i ↦ .atom (Fin.castAdd m₂ i))
  let φ₂' := φ₂.subst (fun i ↦ .atom (Fin.natAdd m₁ i))
  refine ⟨m₁ + m₂, .and φ₁' φ₂', f, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [f] using hf₁ a
    · simpa [f] using hf₂ b
  · change φ₁.eval f₁ ⊓ φ₂.eval f₂ = φ₁'.eval f ⊓ φ₂'.eval f
    rw [prop_eval_subst_atom, prop_eval_subst_atom]
    have hcomp₁ : f ∘ Fin.castAdd m₂ = f₁ := by
      funext i
      simp [f]
    have hcomp₂ : f ∘ Fin.natAdd m₁ = f₂ := by
      funext i
      simp [f]
    rw [hcomp₁, hcomp₂]

/-- `BooleanClosure C` is closed under set difference (`\`). -/
theorem BooleanClosure.sdiff {A : Type u} {C : Set (Language A)} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ BooleanClosure C) (h₂ : L₂ ∈ BooleanClosure C) : L₁ \ L₂ ∈ BooleanClosure C := by
  rw [sdiff_eq]
  exact BooleanClosure.inf h₁ (BooleanClosure.compl h₂)

/-- `BooleanClosure C` is closed under union (`⊔`). -/
theorem BooleanClosure.sup {A : Type u} {C : Set (Language A)} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ BooleanClosure C) (h₂ : L₂ ∈ BooleanClosure C) : L₁ ⊔ L₂ ∈ BooleanClosure C := by
  have heq : L₁ ⊔ L₂ = (L₁ᶜ ⊓ L₂ᶜ)ᶜ := by rw [compl_inf, compl_compl, compl_compl]
  rw [heq]
  exact BooleanClosure.compl
    (BooleanClosure.inf (BooleanClosure.compl h₁) (BooleanClosure.compl h₂))

/-- `BooleanClosure C` contains `⊥` (the empty language). -/
theorem BooleanClosure.bot {A : Type u} (C : Set (Language A)) :
    (⊥ : Language A) ∈ BooleanClosure C := by
  refine ⟨0, .falsum, Fin.elim0, fun i ↦ i.elim0, ?_⟩
  rfl

/-- `BooleanClosure C` contains `⊤` (all words `A*`). -/
theorem BooleanClosure.top {A : Type u} (C : Set (Language A)) :
    (⊤ : Language A) ∈ BooleanClosure C := by
  simpa using BooleanClosure.compl (BooleanClosure.bot C)

/-- `BooleanClosure` is monotone in `C`. -/
theorem booleanClosure_mono {A : Type u} {C₁ C₂ : Set (Language A)} (h : C₁ ⊆ C₂) :
    BooleanClosure C₁ ⊆ BooleanClosure C₂ := by
  rintro L ⟨m, φ, f, hf, rfl⟩
  exact ⟨m, φ, f, fun i ↦ h (hf i), rfl⟩

/-- `BooleanClosure C` is contained in any boolean-closed class containing `C`. -/
theorem booleanClosure_subset_of_closed {A : Type u} {C D : Set (Language A)}
    (hCD : C ⊆ D) (hbot : (⊥ : Language A) ∈ D)
    (hcompl : ∀ L ∈ D, Lᶜ ∈ D) (hinf : ∀ L₁ ∈ D, ∀ L₂ ∈ D, L₁ ⊓ L₂ ∈ D) :
    BooleanClosure C ⊆ D := by
  have hsup : ∀ L₁ ∈ D, ∀ L₂ ∈ D, L₁ ⊔ L₂ ∈ D := by
    intro L₁ h₁ L₂ h₂
    have heq : L₁ ⊔ L₂ = (L₁ᶜ ⊓ L₂ᶜ)ᶜ := by rw [compl_inf, compl_compl, compl_compl]
    rw [heq]
    exact hcompl _ (hinf _ (hcompl _ h₁) _ (hcompl _ h₂))
  rintro L ⟨m, φ, f, hf, rfl⟩
  induction φ with
  | atom i => exact hCD (hf i)
  | falsum => exact hbot
  | and _ _ ih₁ ih₂ => exact hinf _ ih₁ _ ih₂
  | or _ _ ih₁ ih₂ => exact hsup _ ih₁ _ ih₂
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change φ₁.eval f ⇨ φ₂.eval f ∈ D
    rw [himp_eq]
    exact hsup _ ih₂ _ (hcompl _ ih₁)

/-- `BooleanClosure (BooleanClosure C) = BooleanClosure C`. -/
theorem booleanClosure_idem {A : Type u} (C : Set (Language A)) :
    BooleanClosure (BooleanClosure C) = BooleanClosure C :=
  Set.Subset.antisymm
    (booleanClosure_subset_of_closed Set.Subset.rfl (BooleanClosure.bot C)
      (fun _ h ↦ BooleanClosure.compl h) (fun _ h₁ _ h₂ ↦ BooleanClosure.inf h₁ h₂))
    subset_booleanClosure

/-- Characterizes `Σ_1[P]` directly as existential closures over quantifier-free formulas. -/
theorem mem_sigmaLang_one {A : Type u} {P : PredClass} {L : Language A} :
    L ∈ SigmaLang A P 1 ↔
      ∃ (d : ℕ) (φ : FOFormula A d),
        φ.IsQF ∧ φ.UsesPreds P ∧ L = φ.closeEx.language := by
  constructor
  · rintro ⟨φ, ⟨d, ψ, hψ, rfl⟩, hP, rfl⟩
    let ψ' : FOFormula A d := ψ.rename (Fin.cast (Nat.zero_add d))
    refine ⟨d, ψ', FOFormula.isQF_rename _ |>.mpr (BoolComb.isQF_iff.mp hψ),
      FOFormula.usesPreds_rename _ |>.mpr (FOFormula.usesPreds_exBlock.mp hP), ?_⟩
    ext w
    rw [FOFormula.mem_language, FOFormula.realize_exBlock, FOFormula.mem_language_closeEx]
    refine exists_congr fun pos ↦ ?_
    simp only [ψ', FOFormula.realize_rename]
    have hcomp : pos ∘ Fin.cast (Nat.zero_add d) = Fin.append Fin.elim0 pos := by
      funext j
      have hnat : j = Fin.natAdd 0 (j.cast (Nat.zero_add d)) := Fin.ext (by simp)
      conv_rhs => rw [hnat]
      rw [Fin.append_right]
      rfl
    rw [hcomp]
  · rintro ⟨d, ψ, hψ, hP, rfl⟩
    let ψ' : FOFormula A (0 + d) := ψ.rename (Fin.cast (Nat.zero_add d).symm)
    refine ⟨ψ'.exBlock d, ⟨d, ψ', BoolComb.isQF_iff.mpr (FOFormula.isQF_rename _ |>.mpr hψ), rfl⟩,
      FOFormula.usesPreds_exBlock.mpr (FOFormula.usesPreds_rename _ |>.mpr hP), ?_⟩
    ext w
    rw [FOFormula.mem_language_closeEx, FOFormula.mem_language, FOFormula.realize_exBlock]
    refine exists_congr fun pos ↦ ?_
    simp only [ψ', FOFormula.realize_rename]
    have hcomp : Fin.append Fin.elim0 pos ∘ Fin.cast (Nat.zero_add d).symm = pos := by
      funext j
      have hnat : j.cast (Nat.zero_add d).symm = Fin.natAdd 0 j := Fin.ext (by simp)
      simp only [Function.comp_apply, hnat, Fin.append_right]
    rw [hcomp]

/-- Characterizes `Π_1[P]` directly as universal closures over quantifier-free formulas. -/
theorem mem_piLang_one {A : Type u} {P : PredClass} {L : Language A} :
    L ∈ PiLang A P 1 ↔
      ∃ (d : ℕ) (φ : FOFormula A d),
        φ.IsQF ∧ φ.UsesPreds P ∧ L = φ.closeAll.language := by
  constructor
  · rintro ⟨φ, ⟨d, ψ, hψ, rfl⟩, hP, rfl⟩
    let ψ' : FOFormula A d := ψ.rename (Fin.cast (Nat.zero_add d))
    refine ⟨d, ψ', FOFormula.isQF_rename _ |>.mpr (BoolComb.isQF_iff.mp hψ),
      FOFormula.usesPreds_rename _ |>.mpr (FOFormula.usesPreds_allBlock.mp hP), ?_⟩
    ext w
    rw [FOFormula.mem_language, FOFormula.realize_allBlock, FOFormula.mem_language_closeAll]
    refine forall_congr' fun pos ↦ ?_
    simp only [ψ', FOFormula.realize_rename]
    have hcomp : pos ∘ Fin.cast (Nat.zero_add d) = Fin.append Fin.elim0 pos := by
      funext j
      have hnat : j = Fin.natAdd 0 (j.cast (Nat.zero_add d)) := Fin.ext (by simp)
      conv_rhs => rw [hnat]
      rw [Fin.append_right]
      rfl
    rw [hcomp]
  · rintro ⟨d, ψ, hψ, hP, rfl⟩
    let ψ' : FOFormula A (0 + d) := ψ.rename (Fin.cast (Nat.zero_add d).symm)
    refine ⟨ψ'.allBlock d, ⟨d, ψ', BoolComb.isQF_iff.mpr (FOFormula.isQF_rename _ |>.mpr hψ), rfl⟩,
      FOFormula.usesPreds_allBlock.mpr (FOFormula.usesPreds_rename _ |>.mpr hP), ?_⟩
    ext w
    rw [FOFormula.mem_language_closeAll, FOFormula.mem_language, FOFormula.realize_allBlock]
    refine forall_congr' fun pos ↦ ?_
    simp only [ψ', FOFormula.realize_rename]
    have hcomp : Fin.append Fin.elim0 pos ∘ Fin.cast (Nat.zero_add d).symm = pos := by
      funext j
      have hnat : j.cast (Nat.zero_add d).symm = Fin.natAdd 0 j := Fin.ext (by simp)
      simp only [Function.comp_apply, hnat, Fin.append_right]
    rw [hcomp]

/-- Semantic equivalence of formulas with `d` free variables. -/
def FormulaEquiv {A : Type u} {d : ℕ} (φ ψ : FOFormula A d) : Prop :=
  ∀ (w : List A) (pos : Fin d → Fin w.length), φ.Realize w pos ↔ ψ.Realize w pos

/-- Helper translating a boolean combination of `IsAlternationLevel b k` formulas into an
equivalent boolean combination of `IsAlternationLevel (!b) k` formulas preserving `UsesPreds P`. -/
private theorem exists_boolComb_flip {A : Type u} {P : PredClass} :
    ∀ (k : ℕ) (b : Bool) {d : ℕ} (φ : FOFormula A d),
      BoolComb (IsAlternationLevel b k) φ → φ.UsesPreds P →
      ∃ ψ : FOFormula A d,
        BoolComb (IsAlternationLevel (!b) k) ψ ∧ ψ.UsesPreds P ∧ FormulaEquiv φ ψ := by
  intro k
  induction k with
  | zero =>
    intro b d φ hφ hP
    exact ⟨φ, hφ, hP, fun _ _ ↦ Iff.rfl⟩
  | succ k ih =>
    intro b d φ hφ hP
    induction hφ with
    | of hbase =>
      cases b with
      | true =>
        rcases hbase with ⟨m, χ, hχ, rfl⟩
        have hχP : χ.UsesPreds P := FOFormula.usesPreds_exBlock.mp hP
        obtain ⟨χ', hχ', hχ'P, heq⟩ := ih false χ hχ hχP
        refine ⟨(χ'.not.allBlock m).not, .not (.of ⟨m, χ'.not, .not hχ', rfl⟩), ?_, ?_⟩
        · simpa using hχ'P
        · intro w pos
          simp only [FOFormula.realize_not, FOFormula.realize_allBlock, FOFormula.realize_exBlock,
            not_forall, Classical.not_not]
          exact exists_congr fun tail ↦ heq w (Fin.append pos tail)
      | false =>
        rcases hbase with ⟨m, χ, hχ, rfl⟩
        have hχP : χ.UsesPreds P := FOFormula.usesPreds_allBlock.mp hP
        obtain ⟨χ', hχ', hχ'P, heq⟩ := ih true χ hχ hχP
        refine ⟨(χ'.not.exBlock m).not, .not (.of ⟨m, χ'.not, .not hχ', rfl⟩), ?_, ?_⟩
        · simpa using hχ'P
        · intro w pos
          simp only [FOFormula.realize_not, FOFormula.realize_exBlock, FOFormula.realize_allBlock,
            not_exists, Classical.not_not]
          exact forall_congr' fun tail ↦ heq w (Fin.append pos tail)
    | falsum => exact ⟨.falsum, .falsum, trivial, fun _ _ ↦ Iff.rfl⟩
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨ψ₁, hψ₁, hP₁, heq₁⟩ := ih₁ hP.1
      obtain ⟨ψ₂, hψ₂, hP₂, heq₂⟩ := ih₂ hP.2
      exact ⟨.imp ψ₁ ψ₂, .imp hψ₁ hψ₂, ⟨hP₁, hP₂⟩,
        fun w pos ↦ imp_congr (heq₁ w pos) (heq₂ w pos)⟩

/-- Complementation duality between `Π_k[P]` and `Σ_k[P]` for all `k ≥ 1`. -/
theorem mem_piLang_iff_compl_mem_sigmaLang {A : Type u} {P : PredClass} {k : ℕ} (hk : 1 ≤ k)
    {L : Language A} :
    L ∈ PiLang A P k ↔ Lᶜ ∈ SigmaLang A P k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  constructor
  · rintro ⟨φ, ⟨m, ψ, hψ, rfl⟩, hP, rfl⟩
    have hψP : ψ.UsesPreds P := FOFormula.usesPreds_allBlock.mp hP
    obtain ⟨ψ', hψ', hψ'P, heq⟩ := exists_boolComb_flip k' true ψ hψ hψP
    refine ⟨ψ'.not.exBlock (d := 0) m, ⟨m, ψ'.not, .not hψ', rfl⟩, ?_, ?_⟩
    · simpa using hψ'P
    · ext w
      change w ∉ (ψ.allBlock (d := 0) m).language ↔ w ∈ (ψ'.not.exBlock (d := 0) m).language
      simp only [FOFormula.mem_language, FOFormula.realize_allBlock, FOFormula.realize_exBlock,
        FOFormula.realize_not, not_forall]
      exact exists_congr fun tail ↦ not_congr (heq w (Fin.append Fin.elim0 tail))
  · rintro ⟨φ, ⟨m, ψ, hψ, rfl⟩, hP, hL⟩
    have hψP : ψ.UsesPreds P := FOFormula.usesPreds_exBlock.mp hP
    obtain ⟨ψ', hψ', hψ'P, heq⟩ := exists_boolComb_flip k' false ψ hψ hψP
    refine ⟨ψ'.not.allBlock (d := 0) m, ⟨m, ψ'.not, .not hψ', rfl⟩, ?_, ?_⟩
    · simpa using hψ'P
    · ext w
      have hcw : w ∉ L ↔ w ∈ (ψ.exBlock (d := 0) m).language := Set.ext_iff.mp hL w
      rw [← not_iff_not, hcw]
      simp only [FOFormula.mem_language, FOFormula.realize_exBlock, FOFormula.realize_allBlock,
        FOFormula.realize_not, not_forall, Classical.not_not]
      exact exists_congr fun tail ↦ heq w (Fin.append Fin.elim0 tail)

/-- `L ∈ Σ_k[P]` iff `Lᶜ ∈ Π_k[P]` for all `k ≥ 1`. -/
theorem mem_sigmaLang_iff_compl_mem_piLang {A : Type u} {P : PredClass} {k : ℕ} (hk : 1 ≤ k)
    {L : Language A} :
    L ∈ SigmaLang A P k ↔ Lᶜ ∈ PiLang A P k := by
  rw [mem_piLang_iff_compl_mem_sigmaLang hk, compl_compl]

/-- `BΣ_k[P]` coincides with the boolean closure of `Π_k[P]` for all `k ≥ 1`. -/
theorem bSigmaLang_eq_booleanClosure_piLang {A : Type u} {P : PredClass} {k : ℕ} (hk : 1 ≤ k) :
    BSigmaLang A P k = BooleanClosure (PiLang A P k) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine booleanClosure_subset_of_closed (fun L hL ↦ ?_) (BooleanClosure.bot _)
      (fun _ h ↦ BooleanClosure.compl h) (fun _ h₁ _ h₂ ↦ BooleanClosure.inf h₁ h₂)
    have hc : Lᶜ ∈ PiLang A P k := (mem_sigmaLang_iff_compl_mem_piLang hk).mp hL
    simpa using BooleanClosure.compl (subset_booleanClosure hc)
  · refine booleanClosure_subset_of_closed (fun L hL ↦ ?_) (BooleanClosure.bot _)
      (fun _ h ↦ BooleanClosure.compl h) (fun _ h₁ _ h₂ ↦ BooleanClosure.inf h₁ h₂)
    have hc : Lᶜ ∈ SigmaLang A P k := (mem_piLang_iff_compl_mem_sigmaLang hk).mp hL
    have hcc : Lᶜᶜ ∈ BSigmaLang A P k := BooleanClosure.compl (subset_booleanClosure hc)
    simpa only [compl_compl] using hcc

/-- **Conjecture 1** (`\label{conjecture.main}`, `main.tex:86-91`): for `k > 0`,
`Σ_k[𝒩] ∩ Reg = Σ_k[Reg]` and `BΣ_k[𝒩] ∩ Reg = BΣ_k[Reg]`. -/
def CentralConjecture (A : Type u) (k : ℕ) : Prop :=
  (SigmaLang A allNumPreds k ∩ {L | L.IsRegular} = SigmaLang A (regNumPreds A) k) ∧
    (BSigmaLang A allNumPreds k ∩ {L | L.IsRegular} = BSigmaLang A (regNumPreds A) k)

/-- Characterization of `CentralConjecture`. -/
theorem centralConjecture_iff {A : Type u} {k : ℕ} :
    CentralConjecture A k ↔
      (SigmaLang A allNumPreds k ∩ {L | L.IsRegular} = SigmaLang A (regNumPreds A) k) ∧
      (BSigmaLang A allNumPreds k ∩ {L | L.IsRegular} = BSigmaLang A (regNumPreds A) k) :=
  Iff.rfl

/-- Section 1.2 complementation remark (`main.tex:93`): if Conjecture 1 holds for `Σ_k` sentences
(`k > 0`), then the corresponding equality holds for `Π_k` sentences as well. -/
theorem pi_conjecture_of_sigma_conjecture {A : Type u} {k : ℕ} (hk : 1 ≤ k)
    (h : SigmaLang A allNumPreds k ∩ {L | L.IsRegular} = SigmaLang A (regNumPreds A) k) :
    PiLang A allNumPreds k ∩ {L | L.IsRegular} = PiLang A (regNumPreds A) k := by
  ext L
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_piLang_iff_compl_mem_sigmaLang hk]
  have hreg : L.IsRegular ↔ Lᶜ.IsRegular := Language.IsRegular_compl.symm
  rw [hreg]
  exact Set.ext_iff.mp h Lᶜ

end Papers.arxiv_2208_10480
