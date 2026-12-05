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

public import Papers.arxiv_2208_10480.Ceiling
public import Papers.arxiv_2208_10480.NormalForm
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Proof of the Main Theorem (`BΣ_1` Case) and Conforming-Formula Ceiling (Sections 5 & 6)

This module formalizes Section 5 (`\label{section.mainproof}`, `main.tex:248-294`), Theorem 1
(`\label{theorem.main}`, `main.tex:97-102`), the Section 6 conforming-formula ceiling
(`\label{section.furtherwork}`, `main.tex:296-304`), and the Section 1.1 divisibility example
(`main.tex:65-66`) from Andreas Krebs and Howard Straubing, *Regular languages defined by
first-order formulas without quantifier alternation* (`arXiv:2208.10480`).

## Main definitions

* `Papers.arxiv_2208_10480.Pi1At`, `Papers.arxiv_2208_10480.Pi1PosLang`: `Π_1[P]` languages of
  fixed (resp. positive) quantifier-block size.
* `Papers.arxiv_2208_10480.iterDiffLang`: right-nested iterated difference of a list of
  languages.
* `Papers.arxiv_2208_10480.IsDerivedLang`, `Papers.arxiv_2208_10480.IsDerivedQF`:
  `L`-derived languages and `L`-derived quantifier-free formulas (`main.tex:258-264`).
* `Papers.arxiv_2208_10480.IsConforming`, `Papers.arxiv_2208_10480.conformingCeiling`:
  conforming formulas and the generalized ceiling `L̂` from Section 6 (`main.tex:298-304`).

## Main results

* `Papers.arxiv_2208_10480.exists_derived_iterDiff`: the inductive rewriting theorem of
  Section 5 (`main.tex:266-293`), replacing every quantifier-free matrix in an iterated difference
  of `Π_1` sentences by an `L`-derived quantifier-free formula.
* `Papers.arxiv_2208_10480.bSigma1_inter_reg_eq` and `Papers.arxiv_2208_10480.theorem_main`:
  Theorem 1 (`\label{theorem.main}`, `main.tex:97-102`) — `Σ_1[𝒩] ∩ Reg = Σ_1[Reg]` and
  `BΣ_1[𝒩] ∩ Reg = BΣ_1[Reg]`.
* `Papers.arxiv_2208_10480.centralConjecture_one`: Conjecture 1 holds at `k = 1`.
* `Papers.arxiv_2208_10480.conformingCeiling_properties`: the generalized ceiling `L̂` of
  Section 6 is a conforming formula satisfying Properties 1–3 of Proposition 1 (`main.tex:303`).
* `Papers.arxiv_2208_10480.introExample_aacbcbcc_mem` and
  `Papers.arxiv_2208_10480.introExample_aacbbbcc_not_mem`: concrete verification of the
  Section 1.1 divisibility sentence (`main.tex:65-66`).
-/

public section

namespace Papers.arxiv_2208_10480

open Cslib.Logic.PL

universe u

variable {A : Type u}

/-! ### Uniform-width iterated-difference representation of `BΣ_1` (`main.tex:250-256`) -/

/-- Languages definable by a `Π_1[P]` sentence with quantifier block size exactly `d`. -/
def Pi1At (A : Type u) (P : PredClass) (d : ℕ) : Set (Language A) :=
  {L | ∃ φ : FOFormula A d, φ.IsQF ∧ φ.UsesPreds P ∧ L = φ.closeAll.language}

/-- Membership characterization for `Pi1At`. -/
theorem mem_pi1At_iff {P : PredClass} {d : ℕ} {L : Language A} :
    L ∈ Pi1At A P d ↔
      ∃ φ : FOFormula A d, φ.IsQF ∧ φ.UsesPreds P ∧ L = φ.closeAll.language :=
  Iff.rfl

/-- Languages definable by a `Π_1[P]` sentence with positive quantifier block size `d > 0`. -/
def Pi1PosLang (A : Type u) (P : PredClass) : Set (Language A) :=
  {L | ∃ d : ℕ, 0 < d ∧ L ∈ Pi1At A P d}

/-- Membership characterization for `Pi1PosLang`. -/
theorem mem_pi1PosLang_iff {P : PredClass} {L : Language A} :
    L ∈ Pi1PosLang A P ↔ ∃ d : ℕ, 0 < d ∧ L ∈ Pi1At A P d :=
  Iff.rfl

/-- Every `Pi1At A P d` language belongs to `PiLang A P 1`. -/
theorem pi1At_subset_pi1 {P : PredClass} (d : ℕ) : Pi1At A P d ⊆ PiLang A P 1 := by
  intro L hL
  obtain ⟨φ, hφ, hP, rfl⟩ := mem_pi1At_iff.mp hL
  exact mem_piLang_one.mpr ⟨d, φ, hφ, hP, rfl⟩

/-- `⊤` (all words `A*`) belongs to `Pi1At A P 1`. -/
theorem top_mem_pi1At_one (A : Type u) (P : PredClass) : (⊤ : Language A) ∈ Pi1At A P 1 := by
  refine mem_pi1At_iff.mpr ⟨FOFormula.verum, FOFormula.isQF_verum, FOFormula.usesPreds_verum, ?_⟩
  ext w
  change True ↔ w ∈ (FOFormula.verum : FOFormula A 1).closeAll.language
  rw [FOFormula.mem_language_closeAll]
  simp

/-- The singleton empty-word language `{[]}` belongs to `Pi1At A P 1` via `∀ x, ⊥`. -/
theorem emptyWord_mem_pi1At_one (A : Type u) (P : PredClass) :
    ({[]} : Language A) ∈ Pi1At A P 1 := by
  refine mem_pi1At_iff.mpr ⟨FOFormula.falsum, FOFormula.isQF_falsum,
    FOFormula.usesPreds_falsum, ?_⟩
  ext w
  change w = [] ↔ w ∈ (FOFormula.falsum : FOFormula A 1).closeAll.language
  rw [FOFormula.mem_language_closeAll]
  simp only [FOFormula.realize_falsum]
  constructor
  · rintro rfl pos
    exact (pos 0).elim0
  · intro h
    cases w with
    | nil => rfl
    | cons a w => exact (h fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩).elim

/-- Adding dummy variables (`main.tex:256`): for `0 < d₁ ≤ d₂`, `Pi1At A P d₁ ⊆ Pi1At A P d₂`. -/
theorem pi1At_pad {P : PredClass} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    Pi1At A P d₁ ⊆ Pi1At A P d₂ := by
  intro L hL
  obtain ⟨φ, hφ, hP, rfl⟩ := mem_pi1At_iff.mp hL
  refine mem_pi1At_iff.mpr ⟨φ.rename (Fin.castLE hle),
    (FOFormula.isQF_rename _).mpr hφ, (FOFormula.usesPreds_rename _).mpr hP, ?_⟩
  ext w
  rw [FOFormula.mem_language_closeAll, FOFormula.mem_language_closeAll]
  simp only [FOFormula.realize_rename]
  constructor
  · intro h pos
    exact h (pos ∘ Fin.castLE hle)
  · intro h pos
    cases hw : w.length with
    | zero => exact (pos ⟨0, hd₁⟩ |>.cast hw).elim0
    | succ n =>
      let i₀ : Fin w.length := ⟨0, by omega⟩
      let pos' : Fin d₂ → Fin w.length := fun j ↦
        if hj : j.val < d₁ then pos ⟨j.val, hj⟩ else i₀
      have hcomp : pos' ∘ Fin.castLE hle = pos := by
        funext j
        simp [pos', j.isLt]
      simpa [hcomp] using h pos'

/-- Same-width `Π_1` sentences are closed under conjunction without increasing the number of
variables (`main.tex:252`). -/
theorem pi1At_inf {P : PredClass} {d : ℕ} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ Pi1At A P d) (h₂ : L₂ ∈ Pi1At A P d) :
    L₁ ⊓ L₂ ∈ Pi1At A P d := by
  obtain ⟨φ₁, hφ₁, hP₁, rfl⟩ := mem_pi1At_iff.mp h₁
  obtain ⟨φ₂, hφ₂, hP₂, rfl⟩ := mem_pi1At_iff.mp h₂
  refine mem_pi1At_iff.mpr ⟨φ₁.and φ₂, FOFormula.isQF_and.mpr ⟨hφ₁, hφ₂⟩,
    FOFormula.usesPreds_and.mpr ⟨hP₁, hP₂⟩, ?_⟩
  ext w
  change (w ∈ φ₁.closeAll.language ∧ w ∈ φ₂.closeAll.language) ↔
    w ∈ (φ₁.and φ₂).closeAll.language
  simp only [FOFormula.mem_language_closeAll, FOFormula.realize_and, forall_and]

/-- `Π_1` sentences are closed under disjunction by renaming variables disjointly
(`∀ x φ(x) ∨ ∀ x ψ(x) ≡ ∀ x x' (φ(x) ∨ ψ(x'))`, `main.tex:251`). -/
theorem pi1At_sup {P : PredClass} {d₁ d₂ : ℕ} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ Pi1At A P d₁) (h₂ : L₂ ∈ Pi1At A P d₂) :
    L₁ ⊔ L₂ ∈ Pi1At A P (d₁ + d₂) := by
  obtain ⟨φ₁, hφ₁, hP₁, rfl⟩ := mem_pi1At_iff.mp h₁
  obtain ⟨φ₂, hφ₂, hP₂, rfl⟩ := mem_pi1At_iff.mp h₂
  let ψ : FOFormula A (d₁ + d₂) :=
    (φ₁.rename (Fin.castAdd d₂)).or (φ₂.rename (Fin.natAdd d₁))
  refine mem_pi1At_iff.mpr ⟨ψ, by simp [ψ, hφ₁, hφ₂], by simp [ψ, hP₁, hP₂], ?_⟩
  ext w
  change (w ∈ φ₁.closeAll.language ∨ w ∈ φ₂.closeAll.language) ↔ w ∈ ψ.closeAll.language
  simp only [FOFormula.mem_language_closeAll, ψ, FOFormula.realize_or, FOFormula.realize_rename]
  constructor
  · rintro (h | h) pos
    · exact Or.inl (h (pos ∘ Fin.castAdd d₂))
    · exact Or.inr (h (pos ∘ Fin.natAdd d₁))
  · intro h
    by_cases h₁' : ∀ pos₁ : Fin d₁ → Fin w.length, φ₁.Realize w pos₁
    · exact Or.inl h₁'
    · right
      push Not at h₁'
      obtain ⟨pos₁, hnot₁⟩ := h₁'
      intro pos₂
      have hdisj := h (Fin.append pos₁ pos₂)
      have hleft : Fin.append pos₁ pos₂ ∘ Fin.castAdd d₂ = pos₁ := by
        funext j
        simp
      have hright : Fin.append pos₁ pos₂ ∘ Fin.natAdd d₁ = pos₂ := by
        funext j
        simp
      rw [hleft, hright] at hdisj
      exact hdisj.resolve_left hnot₁

/-- Positive-arity `Π_1[P]` languages are closed under intersection. -/
theorem pi1PosLang_inf {P : PredClass} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ Pi1PosLang A P) (h₂ : L₂ ∈ Pi1PosLang A P) :
    L₁ ⊓ L₂ ∈ Pi1PosLang A P := by
  obtain ⟨d₁, hd₁, hL₁⟩ := mem_pi1PosLang_iff.mp h₁
  obtain ⟨d₂, hd₂, hL₂⟩ := mem_pi1PosLang_iff.mp h₂
  refine mem_pi1PosLang_iff.mpr ⟨max d₁ d₂, lt_of_lt_of_le hd₁ (le_max_left d₁ d₂), ?_⟩
  exact pi1At_inf (pi1At_pad hd₁ (le_max_left d₁ d₂) hL₁) (pi1At_pad hd₂ (le_max_right d₁ d₂) hL₂)

/-- Positive-arity `Π_1[P]` languages are closed under union. -/
theorem pi1PosLang_sup {P : PredClass} {L₁ L₂ : Language A}
    (h₁ : L₁ ∈ Pi1PosLang A P) (h₂ : L₂ ∈ Pi1PosLang A P) :
    L₁ ⊔ L₂ ∈ Pi1PosLang A P := by
  obtain ⟨d₁, hd₁, hL₁⟩ := mem_pi1PosLang_iff.mp h₁
  obtain ⟨d₂, _, hL₂⟩ := mem_pi1PosLang_iff.mp h₂
  exact mem_pi1PosLang_iff.mpr ⟨d₁ + d₂, by omega, pi1At_sup hL₁ hL₂⟩

/-- Every 0-ary `Π_1[P]` sentence lies in the boolean closure of `Pi1PosLang A P` (accounting for
the empty word via `{[]} = ∀ x, ⊥ ∈ Pi1At A P 1`). -/
theorem pi1At_zero_subset_booleanClosure_pi1PosLang (A : Type u) (P : PredClass) :
    Pi1At A P 0 ⊆ BooleanClosure (Pi1PosLang A P) := by
  intro L hL
  obtain ⟨φ, hφ, hP, rfl⟩ := mem_pi1At_iff.mp hL
  let φ' : FOFormula A 1 := φ.rename Fin.elim0
  have hL' : φ'.closeAll.language ∈ Pi1PosLang A P :=
    mem_pi1PosLang_iff.mpr ⟨1, Nat.zero_lt_one, mem_pi1At_iff.mpr
      ⟨φ', (FOFormula.isQF_rename _).mpr hφ, (FOFormula.usesPreds_rename _).mpr hP, rfl⟩⟩
  have hagree : ∀ w : List A, w ≠ [] →
      (w ∈ φ.closeAll.language ↔ w ∈ φ'.closeAll.language) := by
    intro w hw
    rw [FOFormula.mem_language_closeAll, FOFormula.mem_language_closeAll]
    simp only [φ', FOFormula.realize_rename]
    have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    constructor
    · intro h pos
      have hsub : pos ∘ Fin.elim0 = Fin.elim0 := Subsingleton.elim _ _
      rw [hsub]
      exact h Fin.elim0
    · intro h pos
      have hsub : pos = (fun _ : Fin 1 ↦ (⟨0, hpos⟩ : Fin w.length)) ∘ Fin.elim0 :=
        Subsingleton.elim _ _
      rw [hsub]
      exact h (fun _ ↦ ⟨0, hpos⟩)
  by_cases hnil : [] ∈ φ.closeAll.language
  · have heq : φ.closeAll.language = φ'.closeAll.language := by
      ext w
      by_cases hw : w = []
      · subst hw
        refine ⟨fun _ ↦ (FOFormula.mem_language_closeAll _ _).mpr fun pos ↦ (pos 0).elim0,
          fun _ ↦ hnil⟩
      · exact hagree w hw
    rw [heq]
    exact subset_booleanClosure hL'
  · have heq : φ.closeAll.language = φ'.closeAll.language \ {[]} := by
      ext w
      change w ∈ φ.closeAll.language ↔ w ∈ φ'.closeAll.language ∧ w ≠ []
      by_cases hw : w = []
      · subst hw
        simp [hnil]
      · simp [hw, hagree w hw]
    rw [heq]
    exact BooleanClosure.sdiff (subset_booleanClosure hL')
      (subset_booleanClosure (mem_pi1PosLang_iff.mpr
        ⟨1, Nat.zero_lt_one, emptyWord_mem_pi1At_one A P⟩))

/-- `BΣ_1[P]` equals the boolean closure of positive-arity `Π_1[P]` languages. -/
theorem bSigma1Lang_eq_booleanClosure_pi1PosLang (A : Type u) (P : PredClass) :
    BSigmaLang A P 1 = BooleanClosure (Pi1PosLang A P) := by
  rw [bSigmaLang_eq_booleanClosure_piLang le_rfl]
  refine Set.Subset.antisymm ?_ ?_
  · refine booleanClosure_subset_of_closed ?_ (BooleanClosure.bot _)
      (fun _ h ↦ BooleanClosure.compl h) (fun _ h₁ _ h₂ ↦ BooleanClosure.inf h₁ h₂)
    intro L hL
    obtain ⟨d, φ, hφ, hP, rfl⟩ := mem_piLang_one.mp hL
    cases d with
    | zero =>
      exact pi1At_zero_subset_booleanClosure_pi1PosLang A P
        (mem_pi1At_iff.mpr ⟨φ, hφ, hP, rfl⟩)
    | succ d =>
      exact subset_booleanClosure (mem_pi1PosLang_iff.mpr
        ⟨d + 1, Nat.succ_pos d, mem_pi1At_iff.mpr ⟨φ, hφ, hP, rfl⟩⟩)
  · refine booleanClosure_mono fun L hL ↦ ?_
    obtain ⟨d, _, hAt⟩ := mem_pi1PosLang_iff.mp hL
    exact pi1At_subset_pi1 d hAt

/-- Evaluating a positive propositional formula (`IsPosFormula`) at languages in `Pi1PosLang A P`
yields a language in `Pi1PosLang A P` (`main.tex:250-252`). -/
theorem eval_isPosFormula_mem_pi1PosLang {P : PredClass} {V : Type*} {φ : Proposition V}
    (hφ : IsPosFormula φ) {f : V → Language A} (hf : ∀ v, f v ∈ Pi1PosLang A P) :
    φ.eval f ∈ Pi1PosLang A P := by
  induction hφ with
  | atom v => exact hf v
  | verum =>
    have htop : (Proposition.verum : Proposition V).eval f = ⊤ := by
      change (⊥ : Language A) ⇨ ⊥ = ⊤
      simp
    rw [htop]
    exact mem_pi1PosLang_iff.mpr ⟨1, Nat.zero_lt_one, top_mem_pi1At_one A P⟩
  | and _ _ ih₁ ih₂ => exact pi1PosLang_inf ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact pi1PosLang_sup ih₁ ih₂

/-- Right-nested iterated difference of a list of languages:
`[] ↦ ⊥`, `[K₁] ↦ K₁`, `[K₁, K₂, ...] ↦ K₁ \ (K₂ \ ...)`. -/
def iterDiffLang (l : List (Language A)) : Language A :=
  l.foldr (· \ ·) ⊥

@[simp]
theorem iterDiffLang_nil : iterDiffLang ([] : List (Language A)) = ⊥ := by
  rfl

@[simp]
theorem iterDiffLang_singleton (K : Language A) : iterDiffLang [K] = K := by
  simp [iterDiffLang]

theorem iterDiffLang_cons (K : Language A) (l : List (Language A)) :
    iterDiffLang (K :: l) = K \ iterDiffLang l := by
  rfl

/-- Evaluating `iterDiffProp l` at `f` equals `iterDiffLang (l.map fun ψ ↦ ψ.eval f)`. -/
theorem eval_iterDiffProp_eq_iterDiffLang {V : Type*} (l : List (Proposition V))
    (f : V → Language A) :
    (iterDiffProp l).eval f = iterDiffLang (l.map fun ψ ↦ ψ.eval f) := by
  induction l with
  | nil =>
    rw [iterDiffProp_nil, List.map_nil, iterDiffLang_nil]
    rfl
  | cons φ rest ih =>
    cases rest with
    | nil =>
      rw [iterDiffProp_singleton, List.map_singleton, iterDiffLang_singleton]
    | cons ψ rest' =>
      rw [iterDiffProp_cons_cons, eval_propDiff_language, ih]
      rfl

/-- Helper extracting a uniform positive block size `d > 0` for a nonempty list of languages in
`Pi1PosLang A P`. -/
private theorem exists_uniform_pi1At {P : PredClass} :
    ∀ (l : List (Language A)), l ≠ [] → (∀ K ∈ l, K ∈ Pi1PosLang A P) →
      ∃ d : ℕ, 0 < d ∧ ∀ K ∈ l, K ∈ Pi1At A P d := by
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons K rest ih =>
    intro _ hmem
    obtain ⟨d₁, hd₁, hK⟩ := mem_pi1PosLang_iff.mp (hmem K (List.mem_cons_self ..))
    cases rest with
    | nil =>
      refine ⟨d₁, hd₁, fun M hM ↦ ?_⟩
      simp only [List.mem_singleton] at hM
      rwa [hM]
    | cons K' rest' =>
      obtain ⟨d₂, hd₂, hrest⟩ := ih (List.cons_ne_nil _ _) fun M hM ↦
        hmem M (List.mem_cons_of_mem _ hM)
      refine ⟨max d₁ d₂, lt_of_lt_of_le hd₁ (le_max_left d₁ d₂), fun M hM ↦ ?_⟩
      rcases List.mem_cons.mp hM with rfl | hM'
      · exact pi1At_pad hd₁ (le_max_left d₁ d₂) hK
      · exact pi1At_pad hd₂ (le_max_right d₁ d₂) (hrest M hM')

/-- Normal-form representation of `BΣ_1[P]` (`main.tex:254-256`): every language in `BΣ_1[P]` is
an iterated difference `∀ x φ₁ - (∀ x φ₂ - (... - ∀ x φ_{k+1}))` of `k + 1` `Π_1[P]` sentences
with a common positive quantifier block length `d > 0`. -/
theorem exists_iterDiff_pi1At_of_mem_bSigma1Lang {P : PredClass} {L : Language A}
    (hL : L ∈ BSigmaLang A P 1) :
    ∃ (d k : ℕ) (_ : 0 < d) (φs : Fin (k + 1) → FOFormula A d),
      (∀ i, (φs i).IsQF ∧ (φs i).UsesPreds P) ∧
      L = iterDiffLang (List.ofFn fun i ↦ (φs i).closeAll.language) := by
  rw [bSigma1Lang_eq_booleanClosure_pi1PosLang] at hL
  obtain ⟨m, φ, f, hf, rfl⟩ := mem_booleanClosure_iff.mp hL
  by_cases hne : (satSet φ).Nonempty
  · obtain ⟨l, hl_ne, hl_pos, hsat⟩ := exists_iterDiff_posFormula_of_nonempty hne
    have heq : PropEquiv φ (iterDiffProp l) := propEquiv_iff_satSet_eq.mpr hsat.symm
    have heval : φ.eval f = iterDiffLang (l.map fun ψ ↦ ψ.eval f) := by
      rw [propEquiv_eval_language heq f, eval_iterDiffProp_eq_iterDiffLang]
    let Ls : List (Language A) := l.map fun ψ ↦ ψ.eval f
    have hLs_ne : Ls ≠ [] := by
      intro hemp
      exact hl_ne (List.map_eq_nil_iff.mp hemp)
    have hLs_pi1 : ∀ K ∈ Ls, K ∈ Pi1PosLang A P := by
      intro K hK
      rw [List.mem_map] at hK
      obtain ⟨ψ, hψ, rfl⟩ := hK
      exact eval_isPosFormula_mem_pi1PosLang (hl_pos ψ hψ) hf
    obtain ⟨d, hd, hLs_at⟩ := exists_uniform_pi1At Ls hLs_ne hLs_pi1
    have hlen_pos : 0 < Ls.length := List.length_pos_iff.mpr hLs_ne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen_pos)
    have hAt_fin : ∀ i : Fin (k + 1), Ls[i.val]'(by omega) ∈ Pi1At A P d := fun i ↦
      hLs_at _ (List.getElem_mem _)
    choose φs hφs_qf hφs_P hφs_eq using fun i ↦ mem_pi1At_iff.mp (hAt_fin i)
    refine ⟨d, k, hd, φs, fun i ↦ ⟨hφs_qf i, hφs_P i⟩, ?_⟩
    rw [heval]
    congr 1
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact hk
    · intro i h₁ h₂
      have hi : i < k + 1 := by simpa [List.length_ofFn] using h₂
      simp only [List.getElem_ofFn]
      exact hφs_eq ⟨i, hi⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hbot : φ.eval f = ⊥ := by
      have heq : PropEquiv φ .falsum :=
        propEquiv_iff_satSet_eq.mpr (by rw [satSet_falsum]; exact hne)
      rw [propEquiv_eval_language heq f]
      rfl
    refine ⟨1, 1, Nat.zero_lt_one, fun _ ↦ FOFormula.verum,
      fun _ ↦ ⟨FOFormula.isQF_verum, FOFormula.usesPreds_verum⟩, ?_⟩
    have htop : (FOFormula.verum : FOFormula A 1).closeAll.language = ⊤ := by
      ext w
      change w ∈ (FOFormula.verum : FOFormula A 1).closeAll.language ↔ True
      rw [FOFormula.mem_language_closeAll]
      simp
    rw [hbot]
    simp [List.ofFn_succ, iterDiffLang, htop]

/-! ### `L`-derived languages and quantifier-free formulas (`main.tex:258-264`) -/

/-- Inductive definition of `L`-derived languages (`main.tex:258-264`). Since the sole formation
rule for `L`-derived quantifier-free formulas is taking `⌈K⌉_d` (`d > 0`) for an `L`-derived
language `K`, closing under `∀ x ⌈K⌉_d` captures clauses 3 and 4 directly. -/
inductive IsDerivedLang [Finite A] (L : Language A) : Language A → Prop
  | base : IsDerivedLang L L
  | compl {K : Language A} : IsDerivedLang L K → IsDerivedLang L Kᶜ
  | inf {K₁ K₂ : Language A} :
      IsDerivedLang L K₁ → IsDerivedLang L K₂ → IsDerivedLang L (K₁ ⊓ K₂)
  | sup {K₁ K₂ : Language A} :
      IsDerivedLang L K₁ → IsDerivedLang L K₂ → IsDerivedLang L (K₁ ⊔ K₂)
  | forallCeiling {K : Language A} {d : ℕ} :
      IsDerivedLang L K → 0 < d → IsDerivedLang L (ceilingFormula K d).closeAll.language

/-- Inductive definition of `L`-derived quantifier-free formulas (`main.tex:263`): `⌈K⌉_d` for
any `L`-derived language `K` and `d > 0`. -/
inductive IsDerivedQF [Finite A] (L : Language A) : {d : ℕ} → FOFormula A d → Prop
  | ceiling {K : Language A} {d : ℕ} :
      IsDerivedLang L K → 0 < d → IsDerivedQF L (ceilingFormula K d)

/-- Clause 3 of `main.tex:262`: if `θ` is an `L`-derived quantifier-free formula, then
`∀ x θ` is an `L`-derived language. -/
theorem IsDerivedLang.forallBlock [Finite A] {L : Language A} {d : ℕ} {θ : FOFormula A d}
    (hθ : IsDerivedQF L θ) : IsDerivedLang L θ.closeAll.language := by
  cases hθ with
  | ceiling hK hd => exact .forallCeiling hK hd

/-- `L`-derived languages are closed under set difference. -/
theorem IsDerivedLang.sdiff [Finite A] {L K₁ K₂ : Language A}
    (h₁ : IsDerivedLang L K₁) (h₂ : IsDerivedLang L K₂) :
    IsDerivedLang L (K₁ \ K₂) := by
  rw [sdiff_eq]
  exact h₁.inf h₂.compl

/-- Transitivity of `L`-derived languages (`main.tex:291`): if `M` is `L`-derived and `K` is
`M`-derived, then `K` is `L`-derived. -/
theorem IsDerivedLang.trans [Finite A] {L M K : Language A}
    (hLM : IsDerivedLang L M) (hMK : IsDerivedLang M K) :
    IsDerivedLang L K := by
  induction hMK with
  | base => exact hLM
  | compl _ ih => exact ih.compl
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | forallCeiling _ hd ih => exact .forallCeiling ih hd

/-- If `M` is `L`-derived and `θ` is an `M`-derived quantifier-free formula, then `θ` is
`L`-derived. -/
theorem IsDerivedQF.trans [Finite A] {L M : Language A} (hLM : IsDerivedLang L M)
    {d : ℕ} {θ : FOFormula A d} (hθ : IsDerivedQF M θ) :
    IsDerivedQF L θ := by
  cases hθ with
  | ceiling hMK hd => exact .ceiling (hLM.trans hMK) hd

/-- Regularity preservation for `L`-derived languages (`main.tex:272`): when `L` is regular,
every `L`-derived language is regular. -/
theorem IsDerivedLang.isRegular [Finite A] {L K : Language A} (hL : L.IsRegular)
    (hK : IsDerivedLang L K) : K.IsRegular := by
  induction hK with
  | base => exact hL
  | compl _ ih => exact ih.compl
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | @forallCeiling K d _ _ ih =>
    exact (ceilingFormula K d).closeAll.isRegular_language
      (FOFormula.usesPreds_closeAll.mpr (ceilingFormula_usesPreds_reg ih d))

/-- Regularity preservation for `L`-derived quantifier-free formulas (`main.tex:272`): when `L`
is regular, every `L`-derived quantifier-free formula is quantifier-free and uses only regular
numerical predicates. -/
theorem IsDerivedQF.isQF_and_usesPreds_reg [Finite A] {L : Language A} (hL : L.IsRegular)
    {d : ℕ} {θ : FOFormula A d} (hθ : IsDerivedQF L θ) :
    θ.IsQF ∧ θ.UsesPreds (regNumPreds A) := by
  cases hθ with
  | ceiling hK _ =>
    exact ⟨isQF_ceilingFormula _ _, ceilingFormula_usesPreds_reg (hK.isRegular hL) _⟩

/-! ### Main inductive theorem of Section 5 (`main.tex:266-293`) and Theorem 1 -/

/-- Distributivity identity `P ⊓ (Q \ R) = (P ⊓ Q) \ R` (`main.tex:290`). -/
private theorem inf_sdiff_eq_inf_sdiff (P Q R : Language A) :
    P ⊓ (Q \ R) = (P ⊓ Q) \ R := by
  ext w
  change (w ∈ P ∧ (w ∈ Q ∧ w ∉ R)) ↔ ((w ∈ P ∧ w ∈ Q) ∧ w ∉ R)
  exact ⟨fun ⟨hP, hQ, hR⟩ ↦ ⟨⟨hP, hQ⟩, hR⟩, fun ⟨⟨hP, hQ⟩, hR⟩ ↦ ⟨hP, hQ, hR⟩⟩

/-- Set identity from `main.tex:279-286`: if `L = K₁ \ K₂` and `L' ≤ K₁`, then
`L' \ L = L' ⊓ K₂`. -/
private theorem sdiff_sdiff_eq_inf_of_le {L' K₁ K₂ : Language A} (h : L' ≤ K₁) :
    L' \ (K₁ \ K₂) = L' ⊓ K₂ := by
  ext w
  change (w ∈ L' ∧ ¬ (w ∈ K₁ ∧ w ∉ K₂)) ↔ (w ∈ L' ∧ w ∈ K₂)
  constructor
  · rintro ⟨hL', hnot⟩
    refine ⟨hL', ?_⟩
    by_contra hK₂
    exact hnot ⟨h hL', hK₂⟩
  · rintro ⟨hL', hK₂⟩
    exact ⟨hL', fun ⟨_, hnot⟩ ↦ hnot hK₂⟩

/-- **Main Structural Theorem of Section 5** (`main.tex:266-293`): if `L` is defined by an
iterated difference of `k + 1` `Π_1[𝒩]` sentences of common block length `d > 0`, then `L` is
defined by an iterated difference of `k + 1` `Π_1` sentences of block length `d` whose
quantifier-free matrices are all `L`-derived. -/
theorem exists_derived_iterDiff [Finite A] {d : ℕ} (hd : 0 < d) :
    ∀ (k : ℕ) (φs : Fin (k + 1) → FOFormula A d),
      (∀ i, (φs i).IsQF) →
      let L := iterDiffLang (List.ofFn fun i ↦ (φs i).closeAll.language)
      ∃ ψs : Fin (k + 1) → FOFormula A d,
        (∀ i, IsDerivedQF L (ψs i)) ∧
        L = iterDiffLang (List.ofFn fun i ↦ (ψs i).closeAll.language) := by
  intro k
  induction k with
  | zero =>
    intro φs hqf L
    have hL : L = (φs 0).closeAll.language := by
      simp [L, List.ofFn_succ, iterDiffLang]
    refine ⟨fun _ ↦ ceilingFormula L d, fun _ ↦ .ceiling .base hd, ?_⟩
    simpa [List.ofFn_succ, iterDiffLang] using eq_ceiling_closeAll_of_pi1 (hqf 0) hL
  | succ k ih =>
    intro φs hqf L
    let K₁ : Language A := (φs 0).closeAll.language
    let K₂ : Language A :=
      iterDiffLang (List.ofFn fun i : Fin (k + 1) ↦ (φs i.succ).closeAll.language)
    have hL_eq : L = K₁ \ K₂ := by
      simp [L, K₁, K₂, List.ofFn_succ, iterDiffLang_cons]
    let L' : Language A := (ceilingFormula L d).closeAll.language
    -- Step 1: L ≤ L' ≤ K₁, so L' \ L = L' ⊓ K₂.
    have hL_le_L' : L ≤ L' := le_ceiling_closeAll L d
    have hL_le_K₁ : L ≤ K₁ := hL_eq ▸ sdiff_le
    have hL'_le_K₁ : L' ≤ K₁ := by
      calc L' ≤ (ceilingFormula K₁ d).closeAll.language := ceiling_closeAll_mono hL_le_K₁ d
        _ = K₁ := (eq_ceiling_closeAll_of_pi1 (hqf 0) rfl).symm
    have hdiff_eq : L' \ L = L' ⊓ K₂ := by
      rw [hL_eq]
      exact sdiff_sdiff_eq_inf_of_le hL'_le_K₁
    -- Step 2: Express L' ⊓ K₂ as an iterated difference of `k + 1` `Π_1` sentences of width `d`.
    let φs' : Fin (k + 1) → FOFormula A d :=
      Fin.cases ((ceilingFormula L d).and (φs 1)) (fun i ↦ φs i.succ.succ)
    have hqf' : ∀ i : Fin (k + 1), (φs' i).IsQF := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact FOFormula.isQF_and.mpr ⟨isQF_ceilingFormula L d, hqf 1⟩
      · exact hqf j.succ.succ
    have hhead : (φs' 0).closeAll.language = L' ⊓ (φs 1).closeAll.language := by
      ext w
      change w ∈ ((ceilingFormula L d).and (φs 1)).closeAll.language ↔
        w ∈ L' ∧ w ∈ (φs 1).closeAll.language
      simp only [L', FOFormula.mem_language_closeAll, FOFormula.realize_and, forall_and]
    have hL'_diff_rep :
        L' \ L = iterDiffLang (List.ofFn fun i : Fin (k + 1) ↦ (φs' i).closeAll.language) := by
      rw [hdiff_eq]
      have hK₂ : K₂ = (φs 1).closeAll.language \
          iterDiffLang (List.ofFn fun j : Fin k ↦ (φs j.succ.succ).closeAll.language) := by
        simp [K₂, List.ofFn_succ, iterDiffLang_cons]
      have hrhs :
          iterDiffLang (List.ofFn fun i : Fin (k + 1) ↦ (φs' i).closeAll.language) =
          (L' ⊓ (φs 1).closeAll.language) \
            iterDiffLang (List.ofFn fun j : Fin k ↦ (φs j.succ.succ).closeAll.language) := by
        rw [List.ofFn_succ, iterDiffLang_cons, hhead]
        rfl
      rw [hK₂, hrhs, inf_sdiff_eq_inf_sdiff]
    -- Step 3: Apply induction hypothesis to `L' \ L` and lift derivedness to `L`.
    obtain ⟨ψs', hψs'_der, hψs'_eq⟩ := ih φs' hqf'
    rw [← hL'_diff_rep] at hψs'_der hψs'_eq
    have hL'_der : IsDerivedLang L L' := .forallCeiling .base hd
    have hdiff_der : IsDerivedLang L (L' \ L) := hL'_der.sdiff .base
    let ψs : Fin (k + 2) → FOFormula A d := Fin.cons (ceilingFormula L d) ψs'
    refine ⟨ψs, fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact .ceiling .base hd
      · exact (hψs'_der j).trans hdiff_der
    · have hrhs :
          iterDiffLang (List.ofFn fun i : Fin (k + 2) ↦ (ψs i).closeAll.language) =
          L' \ (L' \ L) := by
        rw [List.ofFn_succ, iterDiffLang_cons]
        simp only [ψs, Fin.cons_zero, Fin.cons_succ]
        rw [← hψs'_eq]
      rw [hrhs]
      ext w
      change w ∈ L ↔ (w ∈ L' ∧ ¬ (w ∈ L' ∧ w ∉ L))
      constructor
      · intro hw
        exact ⟨hL_le_L' hw, fun ⟨_, hnot⟩ ↦ hnot hw⟩
      · rintro ⟨hL'w, hnot⟩
        by_contra hLw
        exact hnot ⟨hL'w, hLw⟩

/-- Second part of Theorem 1 (`main.tex:100`): `BΣ_1[𝒩] ∩ Reg = BΣ_1[Reg]`. -/
theorem bSigma1_inter_reg_eq [Finite A] :
    BSigmaLang A allNumPreds 1 ∩ {L | L.IsRegular} = BSigmaLang A (regNumPreds A) 1 := by
  refine Set.Subset.antisymm ?_ (bSigmaLang_reg_subset A 1)
  rintro L ⟨hBSig, hReg⟩
  obtain ⟨d, k, hd, φs, hφs, hL⟩ := exists_iterDiff_pi1At_of_mem_bSigma1Lang hBSig
  obtain ⟨ψs, hψs_der, hψs_eq⟩ := exists_derived_iterDiff hd k φs (fun i ↦ (hφs i).1)
  rw [← hL] at hψs_der hψs_eq
  rw [hψs_eq, bSigmaLang_eq_booleanClosure_piLang le_rfl]
  have hmem_pi1 : ∀ K ∈ List.ofFn (fun i : Fin (k + 1) ↦ (ψs i).closeAll.language),
      K ∈ BooleanClosure (PiLang A (regNumPreds A) 1) := by
    intro K hK
    rw [List.mem_ofFn] at hK
    obtain ⟨i, rfl⟩ := hK
    obtain ⟨hqf, hreg_preds⟩ := (hψs_der i).isQF_and_usesPreds_reg hReg
    exact subset_booleanClosure (mem_piLang_one.mpr ⟨d, ψs i, hqf, hreg_preds, rfl⟩)
  have hfold : ∀ l : List (Language A),
      (∀ K ∈ l, K ∈ BooleanClosure (PiLang A (regNumPreds A) 1)) →
      iterDiffLang l ∈ BooleanClosure (PiLang A (regNumPreds A) 1) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact BooleanClosure.bot _
    | cons K rest ih =>
      intro hl
      rw [iterDiffLang_cons]
      exact BooleanClosure.sdiff (hl K (List.mem_cons_self ..))
        (ih fun M hM ↦ hl M (List.mem_cons_of_mem _ hM))
  exact hfold _ hmem_pi1

/-- **Theorem 1** (`\label{theorem.main}`, `main.tex:97-102`): over any finite alphabet `A`,
`Σ_1[𝒩] ∩ Reg = Σ_1[Reg]` and `BΣ_1[𝒩] ∩ Reg = BΣ_1[Reg]`. -/
theorem theorem_main [Finite A] :
    (SigmaLang A allNumPreds 1 ∩ {L | L.IsRegular} = SigmaLang A (regNumPreds A) 1) ∧
    (BSigmaLang A allNumPreds 1 ∩ {L | L.IsRegular} = BSigmaLang A (regNumPreds A) 1) :=
  ⟨sigma1_inter_reg_eq, bSigma1_inter_reg_eq⟩

/-- Theorem 1 settles Conjecture 1 for `k = 1`. -/
theorem centralConjecture_one [Finite A] : CentralConjecture A 1 :=
  centralConjecture_iff.mpr theorem_main

/-! ### Section 6: Conforming formulas and the generalized ceiling `L̂` (`main.tex:298-304`) -/

/-- A formula `φ : FOFormula A d` is `(F, k, t)`-conforming (`main.tex:300`) if it is a boolean
combination of `Σ_k` formulas, uses only numerical predicates from `F`, and has quantifier depth
at most `t`. -/
def IsConforming (F : PredClass) (k t : ℕ) {d : ℕ} (φ : FOFormula A d) : Prop :=
  BoolComb (IsSigma k) φ ∧ φ.UsesPreds F ∧ φ.quantifierDepth ≤ t

/-- The semantic predicate on word-assignment pairs `(w, pos)` induced by a formula `φ`. -/
def FOFormula.semPred {d : ℕ} (φ : FOFormula A d) :
    ((w : List A) × (Fin d → Fin w.length)) → Prop :=
  fun p ↦ φ.Realize p.1 p.2

/-- Helper: predicates factoring through a map `α → β` to a finite type `β` form a finite set. -/
private theorem finite_setOf_factors {α β : Type*} [Finite β] (π : α → β) :
    Set.Finite {p : α → Prop | ∃ g : β → Prop, p = g ∘ π} := by
  have hsub : {p : α → Prop | ∃ g : β → Prop, p = g ∘ π} =
      Set.range (fun g : β → Prop ↦ g ∘ π) := by
    ext p
    simp [eq_comm]
  rw [hsub]
  exact Set.finite_range _

/-- Helper: every quantifier-free formula using predicates in `F` factors through the finite
signature of atomic letter and `F`-predicate indicators. -/
private theorem factors_of_depth_zero {F : PredClass} {d : ℕ}
    (π : ((w : List A) × (Fin d → Fin w.length)) →
      ((A × Fin d) ⊕ (Σ p : (Σ r : ℕ, {N : NumPred r // N ∈ F r}), (Fin p.1 → Fin d))) → Bool)
    (hπL : ∀ a x w pos, π ⟨w, pos⟩ (.inl (a, x)) = true ↔ w[pos x] = a)
    (hπN : ∀ r (N : {N : NumPred r // N ∈ F r}) vars w pos,
      π ⟨w, pos⟩ (.inr ⟨⟨r, N⟩, vars⟩) = true ↔ N.1 w.length (pos ∘ vars)) :
    ∀ φ : FOFormula A d, φ.UsesPreds F → φ.quantifierDepth ≤ 0 →
      ∃ g, φ.semPred = g ∘ π
  | .letter a x, _, _ => by
    refine ⟨fun b ↦ b (.inl (a, x)) = true, ?_⟩
    funext ⟨w, pos⟩
    exact propext ((FOFormula.realize_letter w a x pos).trans (hπL a x w pos).symm)
  | .num N vars, hφF, _ => by
    have hNF : N ∈ F _ := (FOFormula.usesPreds_num N vars).mp hφF
    refine ⟨fun b ↦ b (.inr ⟨⟨_, ⟨N, hNF⟩⟩, vars⟩) = true, ?_⟩
    funext ⟨w, pos⟩
    exact propext ((FOFormula.realize_num w N vars pos).trans (hπN _ ⟨N, hNF⟩ vars w pos).symm)
  | .falsum, _, _ => by
    refine ⟨fun _ ↦ False, ?_⟩
    funext ⟨w, pos⟩
    exact propext (FOFormula.realize_falsum w pos)
  | .imp φ₁ φ₂, hφF, hdepth => by
    rw [FOFormula.usesPreds_imp] at hφF
    rw [FOFormula.quantifierDepth_imp, max_le_iff] at hdepth
    obtain ⟨g₁, hg₁⟩ := factors_of_depth_zero π hπL hπN φ₁ hφF.1 hdepth.1
    obtain ⟨g₂, hg₂⟩ := factors_of_depth_zero π hπL hπN φ₂ hφF.2 hdepth.2
    refine ⟨fun b ↦ g₁ b → g₂ b, ?_⟩
    funext ⟨w, pos⟩
    have h1 : φ₁.Realize w pos ↔ g₁ (π ⟨w, pos⟩) := (congrFun hg₁ ⟨w, pos⟩).to_iff
    have h2 : φ₂.Realize w pos ↔ g₂ (π ⟨w, pos⟩) := (congrFun hg₂ ⟨w, pos⟩).to_iff
    exact propext ((FOFormula.realize_imp w φ₁ φ₂ pos).trans (imp_congr h1 h2))
  | .ex _, _, hdepth => by
    rw [FOFormula.quantifierDepth_ex] at hdepth
    omega

/-- Helper: every formula of depth `≤ t + 1` using predicates in `F` factors through atomic
indicators together with existential projections of depth-`≤ t` semantic predicates. -/
private theorem factors_of_depth_succ {F : PredClass} {t d : ℕ}
    (prevSet : Set (((w : List A) × (Fin (d + 1) → Fin w.length)) → Prop))
    (hprev : ∀ ψ : FOFormula A (d + 1), ψ.UsesPreds F → ψ.quantifierDepth ≤ t →
      ψ.semPred ∈ prevSet)
    (π : ((w : List A) × (Fin d → Fin w.length)) →
      ((A × Fin d) ⊕
        ((Σ p : (Σ r : ℕ, {N : NumPred r // N ∈ F r}), (Fin p.1 → Fin d)) ⊕ prevSet)) → Bool)
    (hπL : ∀ a x w pos, π ⟨w, pos⟩ (.inl (a, x)) = true ↔ w[pos x] = a)
    (hπN : ∀ r (N : {N : NumPred r // N ∈ F r}) vars w pos,
      π ⟨w, pos⟩ (.inr (.inl ⟨⟨r, N⟩, vars⟩)) = true ↔ N.1 w.length (pos ∘ vars))
    (hπE : ∀ (q : prevSet) w pos,
      π ⟨w, pos⟩ (.inr (.inr q)) = true ↔ ∃ i : Fin w.length, q.1 ⟨w, Fin.snoc pos i⟩) :
    ∀ φ : FOFormula A d, φ.UsesPreds F → φ.quantifierDepth ≤ t + 1 →
      ∃ g, φ.semPred = g ∘ π
  | .letter a x, _, _ => by
    refine ⟨fun b ↦ b (.inl (a, x)) = true, ?_⟩
    funext ⟨w, pos⟩
    exact propext ((FOFormula.realize_letter w a x pos).trans (hπL a x w pos).symm)
  | .num N vars, hφF, _ => by
    have hNF : N ∈ F _ := (FOFormula.usesPreds_num N vars).mp hφF
    refine ⟨fun b ↦ b (.inr (.inl ⟨⟨_, ⟨N, hNF⟩⟩, vars⟩)) = true, ?_⟩
    funext ⟨w, pos⟩
    exact propext ((FOFormula.realize_num w N vars pos).trans (hπN _ ⟨N, hNF⟩ vars w pos).symm)
  | .falsum, _, _ => by
    refine ⟨fun _ ↦ False, ?_⟩
    funext ⟨w, pos⟩
    exact propext (FOFormula.realize_falsum w pos)
  | .imp φ₁ φ₂, hφF, hdepth => by
    rw [FOFormula.usesPreds_imp] at hφF
    rw [FOFormula.quantifierDepth_imp, max_le_iff] at hdepth
    obtain ⟨g₁, hg₁⟩ := factors_of_depth_succ prevSet hprev π hπL hπN hπE φ₁ hφF.1 hdepth.1
    obtain ⟨g₂, hg₂⟩ := factors_of_depth_succ prevSet hprev π hπL hπN hπE φ₂ hφF.2 hdepth.2
    refine ⟨fun b ↦ g₁ b → g₂ b, ?_⟩
    funext ⟨w, pos⟩
    have h1 : φ₁.Realize w pos ↔ g₁ (π ⟨w, pos⟩) := (congrFun hg₁ ⟨w, pos⟩).to_iff
    have h2 : φ₂.Realize w pos ↔ g₂ (π ⟨w, pos⟩) := (congrFun hg₂ ⟨w, pos⟩).to_iff
    exact propext ((FOFormula.realize_imp w φ₁ φ₂ pos).trans (imp_congr h1 h2))
  | .ex ψ, hφF, hdepth => by
    rw [FOFormula.usesPreds_ex] at hφF
    rw [FOFormula.quantifierDepth_ex] at hdepth
    have hmem : ψ.semPred ∈ prevSet := hprev ψ hφF (Nat.le_of_succ_le_succ hdepth)
    refine ⟨fun b ↦ b (.inr (.inr ⟨ψ.semPred, hmem⟩)) = true, ?_⟩
    funext ⟨w, pos⟩
    exact propext ((FOFormula.realize_ex w ψ pos).trans (hπE ⟨ψ.semPred, hmem⟩ w pos).symm)

/-- Every formula of quantifier depth `≤ t` using predicates from a finite predicate family `F`
realizes one of only finitely many distinct semantic predicates (`main.tex:300`). -/
theorem finite_semPred_of_bounded_depth [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) :
    ∀ (t d : ℕ),
      Set.Finite {p : ((w : List A) × (Fin d → Fin w.length)) → Prop |
        ∃ φ : FOFormula A d, φ.UsesPreds F ∧ φ.quantifierDepth ≤ t ∧ p = φ.semPred} := by
  intro t
  induction t with
  | zero =>
    intro d
    classical
    let atomSem :
        ((A × Fin d) ⊕ (Σ p : (Σ r : ℕ, {N : NumPred r // N ∈ F r}), (Fin p.1 → Fin d))) →
          ((w : List A) × (Fin d → Fin w.length)) → Prop
      | .inl (a, x), ⟨w, pos⟩ => w[pos x] = a
      | .inr ⟨⟨_, N⟩, vars⟩, ⟨w, pos⟩ => N.1 w.length (pos ∘ vars)
    let π := fun p idx ↦ decide (atomSem idx p)
    refine (finite_setOf_factors π).subset ?_
    rintro p ⟨φ, hφF, hdepth, rfl⟩
    exact factors_of_depth_zero π
      (fun a x w pos ↦ by simp [π, atomSem])
      (fun r N vars w pos ↦ by simp [π, atomSem])
      φ hφF hdepth
  | succ t ih =>
    intro d
    classical
    let prevSet : Set (((w : List A) × (Fin (d + 1) → Fin w.length)) → Prop) :=
      {p | ∃ φ : FOFormula A (d + 1), φ.UsesPreds F ∧ φ.quantifierDepth ≤ t ∧ p = φ.semPred}
    have : Finite prevSet := (ih (d + 1)).to_subtype
    let atomSem :
        ((A × Fin d) ⊕
          ((Σ p : (Σ r : ℕ, {N : NumPred r // N ∈ F r}), (Fin p.1 → Fin d)) ⊕ prevSet)) →
          ((w : List A) × (Fin d → Fin w.length)) → Prop
      | .inl (a, x), ⟨w, pos⟩ => w[pos x] = a
      | .inr (.inl ⟨⟨_, N⟩, vars⟩), ⟨w, pos⟩ => N.1 w.length (pos ∘ vars)
      | .inr (.inr q), ⟨w, pos⟩ => ∃ i : Fin w.length, q.1 ⟨w, Fin.snoc pos i⟩
    let π := fun p idx ↦ decide (atomSem idx p)
    refine (finite_setOf_factors π).subset ?_
    rintro p ⟨φ, hφF, hdepth, rfl⟩
    exact factors_of_depth_succ prevSet (fun ψ hψF hψd ↦ ⟨ψ, hψF, hψd, rfl⟩) π
      (fun a x w pos ↦ by simp [π, atomSem])
      (fun r N vars w pos ↦ by simp [π, atomSem])
      (fun q w pos ↦ by simp [π, atomSem])
      φ hφF hdepth

/-- Conforming formulas up to semantic equivalence are finite (`main.tex:300`). -/
theorem finite_conforming_semPred [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) :
    Set.Finite {p : ((w : List A) × (Fin d → Fin w.length)) → Prop |
      ∃ φ : FOFormula A d, IsConforming F k t φ ∧ p = φ.semPred} := by
  refine (finite_semPred_of_bounded_depth hF t d).subset ?_
  rintro p ⟨φ, hconf, rfl⟩
  exact ⟨φ, hconf.2.1, hconf.2.2, rfl⟩

/-- The set of semantic predicates realized by `(F, k, t)`-conforming formulas with `d` free
variables. -/
private def conformingSemSet (A : Type u) (F : PredClass) (k t d : ℕ) :
    Set (((w : List A) × (Fin d → Fin w.length)) → Prop) :=
  {p | ∃ φ : FOFormula A d, IsConforming F k t φ ∧ p = φ.semPred}

/-- Representative conforming formula for each semantic predicate in `conformingSemSet`. -/
private noncomputable def conformingRep (A : Type u) (F : PredClass) (k t d : ℕ)
    (p : conformingSemSet A F k t d) : FOFormula A d :=
  Classical.choose p.2

private theorem conformingRep_spec {F : PredClass} {k t d : ℕ}
    (p : conformingSemSet A F k t d) :
    IsConforming F k t (conformingRep A F k t d p) ∧
      p.1 = (conformingRep A F k t d p).semPred :=
  Classical.choose_spec p.2

/-- The conforming type formula `F(u, j)` (`main.tex:302`): finite conjunction of representatives
of all `(F, k, t)`-conforming formulas satisfied by `(u, j)`. -/
noncomputable def conformingType [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ)
    (u : List A) (pos : Fin d → Fin u.length) : FOFormula A d := by
  classical
  let s : Finset (((w : List A) × (Fin d → Fin w.length)) → Prop) :=
    (finite_conforming_semPred (A := A) hF k t d).toFinset
  let satisfied := s.filter fun p ↦ p ⟨u, pos⟩
  exact FOFormula.conj (satisfied.attach.toList.map fun p ↦
    conformingRep A F k t d ⟨p.1, by
      have hp := Finset.mem_filter.mp p.2
      exact (Set.Finite.mem_toFinset _).mp hp.1⟩)

/-- `conformingType` is itself a conforming formula (`main.tex:303`). -/
theorem isConforming_conformingType [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ)
    (u : List A) (pos : Fin d → Fin u.length) :
    IsConforming F k t (conformingType hF k t d u pos) := by
  classical
  unfold conformingType
  refine ⟨BoolComb.conj ?_, FOFormula.usesPreds_conj.mpr ?_, FOFormula.quantifierDepth_conj_le ?_⟩
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    exact (conformingRep_spec _).1.1
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    exact (conformingRep_spec _).1.2.1
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    exact (conformingRep_spec _).1.2.2

/-- Realization of `conformingType`: `(w, i) ⊨ F(u, j)` iff every `(F, k, t)`-conforming formula
satisfied by `(u, j)` is also satisfied by `(w, i)`. -/
theorem realize_conformingType [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ)
    (u : List A) (j : Fin d → Fin u.length) (w : List A) (i : Fin d → Fin w.length) :
    (conformingType hF k t d u j).Realize w i ↔
      ∀ φ : FOFormula A d, IsConforming F k t φ → φ.Realize u j → φ.Realize w i := by
  classical
  unfold conformingType
  rw [FOFormula.realize_conj]
  constructor
  · intro h φ hconf hφu
    have hmemS : φ.semPred ∈ (finite_conforming_semPred (A := A) hF k t d).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨φ, hconf, rfl⟩
    have hmemF : φ.semPred ∈
        ((finite_conforming_semPred (A := A) hF k t d).toFinset.filter fun p ↦ p ⟨u, j⟩) :=
      Finset.mem_filter.mpr ⟨hmemS, hφu⟩
    let pSub : {p // p ∈ (finite_conforming_semPred (A := A) hF k t d).toFinset.filter
        fun p ↦ p ⟨u, j⟩} := ⟨φ.semPred, hmemF⟩
    have hrep_sat := h _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ pSub)))
    have hspec := (conformingRep_spec ⟨φ.semPred, ⟨φ, hconf, rfl⟩⟩).2
    have hiff : φ.Realize w i ↔
        (conformingRep A F k t d ⟨φ.semPred, ⟨φ, hconf, rfl⟩⟩).Realize w i :=
      (congrFun hspec ⟨w, i⟩).to_iff
    exact hiff.mpr hrep_sat
  · intro h ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨p, _, rfl⟩ := hψ
    have hp := Finset.mem_filter.mp p.2
    have hconf_mem : p.1 ∈ conformingSemSet A F k t d := (Set.Finite.mem_toFinset _).mp hp.1
    have hspec := conformingRep_spec ⟨p.1, hconf_mem⟩
    have hrep_u : (conformingRep A F k t d ⟨p.1, hconf_mem⟩).Realize u j :=
      (congrFun hspec.2 ⟨u, j⟩).to_iff.mp hp.2
    exact h _ hspec.1 hrep_u

/-- The set of semantic predicates `F(u, j)` arising from `u ∈ L` and `j : Fin d → Fin u.length`.
-/
private def conformingTypeSet [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) (L : Language A) :
    Set (((w : List A) × (Fin d → Fin w.length)) → Prop) :=
  {p | ∃ (u : List A) (_ : u ∈ L) (j : Fin d → Fin u.length),
    p = (conformingType hF k t d u j).semPred}

private theorem finite_conformingTypeSet [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) (L : Language A) :
    (conformingTypeSet hF k t d L).Finite := by
  refine (finite_conforming_semPred (A := A) hF k t d).subset ?_
  rintro p ⟨u, _, j, rfl⟩
  exact ⟨conformingType hF k t d u j, isConforming_conformingType hF k t d u j, rfl⟩

/-- The generalized conforming-formula ceiling `L̂` of Section 6 (`main.tex:301-303`): finite
disjunction over the finitely many distinct conforming types `F(u, j)` for `u ∈ L` and
`j : Fin d → Fin u.length`. -/
noncomputable def conformingCeiling [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) (L : Language A) :
    FOFormula A d := by
  classical
  exact FOFormula.disj
    ((finite_conformingTypeSet hF k t d L).toFinset.attach.toList.map fun p ↦
      conformingRep A F k t d ⟨p.1, by
        obtain ⟨u, _, j, heq⟩ := (Set.Finite.mem_toFinset _).mp p.2
        exact ⟨conformingType hF k t d u j, isConforming_conformingType hF k t d u j, heq⟩⟩)

/-- `L̂` is itself a conforming formula (`main.tex:303`). -/
theorem isConforming_conformingCeiling [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) (L : Language A) :
    IsConforming F k t (conformingCeiling hF k t d L) := by
  classical
  unfold conformingCeiling
  refine ⟨BoolComb.disj ?_, FOFormula.usesPreds_disj.mpr ?_, FOFormula.quantifierDepth_disj_le ?_⟩
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    exact (conformingRep_spec _).1.1
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    exact (conformingRep_spec _).1.2.1
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    exact (conformingRep_spec _).1.2.2

/-- Realization characterization of the generalized ceiling `L̂`. -/
theorem realize_conformingCeiling [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) (L : Language A)
    (w : List A) (i : Fin d → Fin w.length) :
    (conformingCeiling hF k t d L).Realize w i ↔
      ∃ (u : List A), u ∈ L ∧ ∃ j : Fin d → Fin u.length,
        (conformingType hF k t d u j).Realize w i := by
  classical
  unfold conformingCeiling
  rw [FOFormula.realize_disj]
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    rw [List.mem_map] at hψ
    obtain ⟨p, _, rfl⟩ := hψ
    have hpT : p.1 ∈ conformingTypeSet hF k t d L := (Set.Finite.mem_toFinset _).mp p.2
    obtain ⟨u, huL, j, hp_eq⟩ := hpT
    refine ⟨u, huL, j, ?_⟩
    have hspec := (conformingRep_spec ⟨p.1, ⟨conformingType hF k t d u j,
      isConforming_conformingType hF k t d u j, hp_eq⟩⟩).2
    have hp_val : p.1 ⟨w, i⟩ := (congrFun hspec ⟨w, i⟩).to_iff.mpr hsat
    exact (congrFun hp_eq ⟨w, i⟩).to_iff.mp hp_val
  · rintro ⟨u, huL, j, hsat⟩
    let p := (conformingType hF k t d u j).semPred
    have hpT : p ∈ conformingTypeSet hF k t d L := ⟨u, huL, j, rfl⟩
    let pSub : {q // q ∈ (finite_conformingTypeSet hF k t d L).toFinset} :=
      ⟨p, (Set.Finite.mem_toFinset _).mpr hpT⟩
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ pSub)), ?_⟩
    have hspec := (conformingRep_spec ⟨p, ⟨conformingType hF k t d u j,
      isConforming_conformingType hF k t d u j, rfl⟩⟩).2
    exact (congrFun hspec ⟨w, i⟩).to_iff.mp hsat

/-- Section 6 (`main.tex:303`): the generalized ceiling `L̂` satisfies the first three properties
of Proposition 1 (`L ⊆ ∀ x L̂`, idempotence on `∀ x φ` for conforming `φ`, and monotonicity). -/
theorem conformingCeiling_properties [Finite A] {F : PredClass}
    (hF : Finite (Σ r : ℕ, {N : NumPred r // N ∈ F r})) (k t d : ℕ) :
    (∀ L : Language A, L ≤ (conformingCeiling hF k t d L).closeAll.language) ∧
    (∀ (L : Language A) (φ : FOFormula A d),
      IsConforming F k t φ → L = φ.closeAll.language →
      L = (conformingCeiling hF k t d L).closeAll.language) ∧
    (∀ L₁ L₂ : Language A, L₁ ≤ L₂ →
      (conformingCeiling hF k t d L₁).extLanguage ≤
        (conformingCeiling hF k t d L₂).extLanguage) := by
  refine ⟨fun L w hw ↦ ?_, fun L φ hconf hL ↦ ?_, fun L₁ L₂ hle u hu ↦ ?_⟩
  · refine (FOFormula.mem_language_closeAll _ w).mpr fun i ↦ ?_
    rw [realize_conformingCeiling]
    exact ⟨w, hw, i, (realize_conformingType hF k t d w i w i).mpr fun _ _ h ↦ h⟩
  · refine le_antisymm (fun w hw ↦ (FOFormula.mem_language_closeAll _ w).mpr fun i ↦
      (realize_conformingCeiling hF k t d L w i).mpr
        ⟨w, hw, i, (realize_conformingType hF k t d w i w i).mpr fun _ _ h ↦ h⟩) fun w hw ↦ ?_
    have hw' := (FOFormula.mem_language_closeAll _ w).mp hw
    rw [hL]
    refine (FOFormula.mem_language_closeAll φ w).mpr fun i ↦ ?_
    obtain ⟨u, huL, j, htype⟩ := (realize_conformingCeiling hF k t d L w i).mp (hw' i)
    rw [hL] at huL
    have hφu : φ.Realize u j := (FOFormula.mem_language_closeAll φ u).mp huL j
    exact (realize_conformingType hF k t d u j w i).mp htype φ hconf hφu
  · obtain ⟨pos, hpos, hsat⟩ := FOFormula.mem_extLanguage_iff.mp hu
    refine FOFormula.mem_extLanguage_iff.mpr ⟨pos, hpos, ?_⟩
    obtain ⟨w, hwL₁, j, htype⟩ := (realize_conformingCeiling hF k t d L₁ _ _).mp hsat
    exact (realize_conformingCeiling hF k t d L₂ _ _).mpr ⟨w, hle hwL₁, j, htype⟩

/-! ### Section 1.1 Example (`main.tex:65-66`) and Non-Vacuity Witnesses -/

/-- The 1-indexed divisibility numerical predicate `(x + 1) ∣ (y + 1)` from Section 1.1
(`main.tex:65`). -/
def divPred : NumPred 2 :=
  fun _ pos ↦ (pos 0).val + 1 ∣ (pos 1).val + 1

/-- The Section 1.1 example formula `∀ x ∀ y ((a(x) ∧ b(y)) → x ∣ y)` over `A = Fin 3`
(`0 = a`, `1 = b`, `2 = c`, `main.tex:65-66`). -/
def introDivFormula : FOFormula (Fin 3) 2 :=
  .imp (.and (.letter 0 0) (.letter 1 1)) (.num divPred id)

/-- The sentence `∀ x ∀ y ((a(x) ∧ b(y)) → x ∣ y)` defines a `Π_1[𝒩]` language. -/
theorem introDivSentence_mem_pi1 :
    introDivFormula.closeAll.language ∈ PiLang (Fin 3) allNumPreds 1 :=
  mem_piLang_one.mpr ⟨2, introDivFormula, by simp [introDivFormula],
    FOFormula.usesPreds_allNumPreds _, rfl⟩

/-- Section 1.1 example (`main.tex:66`): `aacbcbcc` satisfies `∀ x ∀ y ((a(x) ∧ b(y)) → x ∣ y)`. -/
theorem introExample_aacbcbcc_mem :
    ([0, 0, 2, 1, 2, 1, 2, 2] : List (Fin 3)) ∈ introDivFormula.closeAll.language := by
  rw [FOFormula.mem_language_closeAll]
  intro pos
  simp only [introDivFormula, FOFormula.realize_imp, FOFormula.realize_and,
    FOFormula.realize_letter, FOFormula.realize_num, Function.comp_id, divPred]
  have hcheck : ∀ x y : Fin ([0, 0, 2, 1, 2, 1, 2, 2] : List (Fin 3)).length,
      ([0, 0, 2, 1, 2, 1, 2, 2] : List (Fin 3))[x] = 0 ∧
      ([0, 0, 2, 1, 2, 1, 2, 2] : List (Fin 3))[y] = 1 →
      x.val + 1 ∣ y.val + 1 := by decide
  exact hcheck (pos 0) (pos 1)

/-- Section 1.1 example (`main.tex:66`): `aacbbbcc` does not satisfy
`∀ x ∀ y ((a(x) ∧ b(y)) → x ∣ y)`, since position 2 (`a`) does not divide position 5 (`b`). -/
theorem introExample_aacbbbcc_not_mem :
    ([0, 0, 2, 1, 1, 1, 2, 2] : List (Fin 3)) ∉ introDivFormula.closeAll.language := by
  rw [FOFormula.mem_language_closeAll]
  intro h
  have h25 := h ![⟨1, by decide⟩, ⟨4, by decide⟩]
  simp only [introDivFormula, FOFormula.realize_imp, FOFormula.realize_and,
    FOFormula.realize_letter, FOFormula.realize_num, Function.comp_id, divPred] at h25
  have hdiv : 2 ∣ 5 := h25 ⟨rfl, rfl⟩
  omega

/-- Non-degenerate joint witness for Theorem 1 (`theorem_main`) and Corollary 2: over `Fin 2`,
the language `L₀ := {w | ∀ i, w[i] = 0}` is a nontrivial regular language (`L₀ ≠ ⊥`, `L₀ ≠ ⊤`)
lying in `Π_1[Reg]`, `BΣ_1[Reg]`, and `Π_1[𝒩] ∩ Reg`. -/
theorem nontrivial_pi1_reg_witness :
    let L₀ : Language (Fin 2) := (FOFormula.letter (0 : Fin 2) (0 : Fin 1)).closeAll.language
    L₀ ≠ ⊥ ∧ L₀ ≠ ⊤ ∧ L₀.IsRegular ∧
      L₀ ∈ PiLang (Fin 2) (regNumPreds (Fin 2)) 1 ∧
      L₀ ∈ BSigmaLang (Fin 2) (regNumPreds (Fin 2)) 1 := by
  intro L₀
  have hpi : L₀ ∈ PiLang (Fin 2) (regNumPreds (Fin 2)) 1 :=
    mem_piLang_one.mpr ⟨1, FOFormula.letter 0 0, FOFormula.isQF_letter 0 0,
      FOFormula.usesPreds_letter 0 0, rfl⟩
  have hreg : L₀.IsRegular := (piLang_reg_subset (Fin 2) 1 hpi).2
  have hbsig : L₀ ∈ BSigmaLang (Fin 2) (regNumPreds (Fin 2)) 1 := by
    rw [bSigmaLang_eq_booleanClosure_piLang le_rfl]
    exact subset_booleanClosure hpi
  have hne_bot : L₀ ≠ ⊥ := by
    intro h
    have hmem : ([0] : List (Fin 2)) ∈ L₀ := by
      rw [FOFormula.mem_language_closeAll]
      intro pos
      have h0 : pos 0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (pos 0).isLt)
      simp [h0]
    rw [h] at hmem
    exact hmem
  have hne_top : L₀ ≠ ⊤ := by
    intro h
    have hmem : ([1] : List (Fin 2)) ∈ L₀ := by rw [h]; trivial
    rw [FOFormula.mem_language_closeAll] at hmem
    have h0 := hmem (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
    simp at h0
  exact ⟨hne_bot, hne_top, hreg, hpi, hbsig⟩

end Papers.arxiv_2208_10480
