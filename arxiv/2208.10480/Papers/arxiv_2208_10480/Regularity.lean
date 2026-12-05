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

public import Papers.arxiv_2208_10480.Defs
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Logics.Propositional.Semantics
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

/-!
# Regularity of Formulas with Regular Numerical Predicates and Ceiling Automata

This module establishes the automata-theoretic regularity results used in Sections 1, 2, 3, and 5
of Andreas Krebs and Howard Straubing, *Regular languages defined by first-order formulas without
quantifier alternation* (`arXiv:2208.10480`).

## Main definitions

* `Papers.arxiv_2208_10480.ceilingPred`: the numerical predicate `R_a^L(x)` defined in
  Section 3 (`main.tex:139-141`).

## Main results

* `Papers.arxiv_2208_10480.isRegular_validStructureLang`: the language of valid
  `{x₁, ..., x_d}`-structures over `A × Finset (Fin d)` is regular (`main.tex:181`).
* `Papers.arxiv_2208_10480.FOFormula.isRegular_extLanguage`: every first-order formula using
  only regular numerical predicates defines a regular extended language.
* `Papers.arxiv_2208_10480.foLang_reg_subset`: `FO[Reg] ⊆ Reg ∩ FO[𝒩]` (`main.tex:75`).
* `Papers.arxiv_2208_10480.isRegular_ceilingPred`: if `L` is regular, then `R_a^L` is a regular
  numerical predicate via the nondeterministic automaton construction in Section 3
  (`main.tex:172-182`).
-/

public section

namespace Papers.arxiv_2208_10480

universe u

variable {A : Type u}

/-! ### Helper regularity closure lemmas -/

/-- Preimage of a regular language along a letter map `List.map f` is regular. -/
theorem isRegular_preimage_map {α β : Type*} (f : α → β) {L : Language β} (hL : L.IsRegular) :
    Language.IsRegular {u : List α | u.map f ∈ L} := by
  obtain ⟨σ, hfin, M, rfl⟩ := hL
  refine ⟨σ, hfin, M.comap f, ?_⟩
  ext u
  rw [DFA.accepts_comap]
  rfl

/-- Helper for rewriting regularity of a language defined by an equivalent predicate. -/
private theorem isRegular_of_iff {α : Type*} {P Q : List α → Prop}
    (h : Language.IsRegular {u | P u}) (hPQ : ∀ u, P u ↔ Q u) :
    Language.IsRegular {u | Q u} :=
  Set.ext hPQ ▸ h

/-- Characterizes `IsValidStructure` by existence and non-duplication of each variable tag. -/
private theorem isValidStructure_iff_forall_exists_unique {d : ℕ}
    (u : List (A × Finset (Fin d))) :
    IsValidStructure u ↔
      ∀ j : Fin d, (∃ i : Fin u.length, j ∈ u[i].2) ∧
        ¬ ∃ i₁ i₂ : Fin u.length, i₁ < i₂ ∧ j ∈ u[i₁].2 ∧ j ∈ u[i₂].2 := by
  rw [isValidStructure_iff]
  constructor
  · rintro ⟨pos, hpos⟩ j
    refine ⟨⟨pos j, (hpos (pos j) j).mpr rfl⟩, fun ⟨i₁, i₂, hlt, h₁, h₂⟩ ↦ ?_⟩
    exact hlt.ne (((hpos i₁ j).mp h₁).symm.trans ((hpos i₂ j).mp h₂))
  · intro h
    choose pos hpos using fun j ↦ (h j).1
    refine ⟨pos, fun i j ↦ ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ hpos j⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (h j).2 ⟨pos j, i, hlt, hpos j, hi⟩
    · exact (h j).2 ⟨i, pos j, hlt, hi, hpos j⟩

/-- The set of legal `{x₁, ..., x_d}`-structures over `A × Finset (Fin d)` is a regular language
(`main.tex:181`). -/
theorem isRegular_validStructureLang (A : Type u) (d : ℕ) :
    (validStructureLang A d).IsRegular := by
  refine isRegular_of_iff
    (Cslib.Language.IsRegular.setOf_forall fun j : Fin d ↦
      (Cslib.Language.IsRegular.setOf_exists_getElem
        fun e : A × Finset (Fin d) ↦ j ∈ e.2).inf
      (Cslib.Language.IsRegular.setOf_exists_lt
        (fun e : A × Finset (Fin d) ↦ j ∈ e.2)
        (fun e : A × Finset (Fin d) ↦ j ∈ e.2)).compl) fun u ↦ ?_
  change (∀ j : Fin d, (∃ i : Fin u.length, j ∈ u[i].2) ∧
      ¬ ∃ i₁ i₂ : Fin u.length, i₁ < i₂ ∧ j ∈ u[i₁].2 ∧ j ∈ u[i₂].2) ↔
    u ∈ validStructureLang A d
  rw [mem_validStructureLang]
  exact (isValidStructure_iff_forall_exists_unique u).symm

/-- Relabeling letter map sending `(a, S) : A × Finset (Fin d)` to the induced tag set over
`Fin r` along `vars : Fin r → Fin d`. -/
private def relabelLetter {d r : ℕ} (vars : Fin r → Fin d) (e : A × Finset (Fin d)) :
    A × Finset (Fin r) :=
  (e.1, Finset.univ.filter fun j : Fin r ↦ vars j ∈ e.2)

/-- Projecting out the last variable `Fin.last d` from an extended letter. -/
private def dropLastVar {d : ℕ} (e : A × Finset (Fin (d + 1))) : A × Finset (Fin d) :=
  (e.1, Finset.univ.filter fun j : Fin d ↦ j.castSucc ∈ e.2)

/-- Every first-order formula using only regular numerical predicates defines a regular language
over `A × Finset (Fin d)`. -/
theorem FOFormula.isRegular_extLanguage {d : ℕ} {φ : FOFormula A d}
    (hφ : φ.UsesPreds (regNumPreds A)) : φ.extLanguage.IsRegular := by
  induction φ with
  | letter a x =>
    have hreg : (validStructureLang A _ ⊓
        {u : List (A × Finset (Fin _)) | ∀ i : Fin u.length, x ∈ u[i].2 → u[i].1 = a}).IsRegular :=
      (isRegular_validStructureLang A _).inf
        (Cslib.Language.IsRegular.setOf_forall_getElem
          fun e : A × Finset (Fin _) ↦ x ∈ e.2 → e.1 = a)
    refine (congrArg Language.IsRegular (Set.ext fun u ↦ ?_)).mp hreg
    change (u ∈ validStructureLang A _ ∧ ∀ i : Fin u.length, x ∈ u[i].2 → u[i].1 = a) ↔
      u ∈ (FOFormula.letter a x).extLanguage
    rw [mem_validStructureLang, isValidStructure_iff, mem_extLanguage_iff]
    constructor
    · rintro ⟨⟨pos, hpos⟩, hlet⟩
      refine ⟨pos, hpos, (realize_letter ..).mpr ?_⟩
      have := hlet (pos x) ((hpos (pos x) x).mpr rfl)
      simpa using this
    · rintro ⟨pos, hpos, hsat⟩
      rw [realize_letter] at hsat
      refine ⟨⟨pos, hpos⟩, fun i hi ↦ ?_⟩
      have hpx : pos x = i := (hpos i x).mp hi
      subst hpx
      simpa using hsat
  | num N vars =>
    have hN : (N.toLanguage A).IsRegular :=
      NumPred.isRegular_iff.mp (mem_regNumPreds.mp ((usesPreds_num N vars).mp hφ))
    have hpre := isRegular_preimage_map (relabelLetter vars) hN
    have hreg := (isRegular_validStructureLang A _).inf hpre
    refine (congrArg Language.IsRegular (Set.ext fun u ↦ ?_)).mp hreg
    change (u ∈ validStructureLang A _ ∧ u.map (relabelLetter vars) ∈ N.toLanguage A) ↔
      u ∈ (FOFormula.num N vars).extLanguage
    rw [mem_validStructureLang, isValidStructure_iff, mem_extLanguage_iff]
    have htag_of : ∀ {pos : Fin _ → Fin u.length},
        (∀ (i : Fin u.length) (j : Fin _), j ∈ u[i].2 ↔ pos j = i) →
        u.map (relabelLetter vars) =
          tagWord (u.map Prod.fst) (fun j ↦ (pos (vars j)).cast (List.length_map _).symm) := by
      intro pos hpos
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        rw [getElem_tagWord]
        simp only [List.getElem_map, relabelLetter, Prod.mk.injEq, true_and]
        ext j
        have hi : i < u.length := by simpa using h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
        simpa [Fin.ext_iff] using hpos ⟨i, hi⟩ (vars j)
    constructor
    · rintro ⟨⟨pos, hpos⟩, hmap⟩
      refine ⟨pos, hpos, (realize_num ..).mpr ?_⟩
      rw [htag_of hpos, NumPred.tagWord_mem_toLanguage] at hmap
      exact hmap
    · rintro ⟨pos, hpos, hsat⟩
      rw [realize_num] at hsat
      refine ⟨⟨pos, hpos⟩, ?_⟩
      rw [htag_of hpos, NumPred.tagWord_mem_toLanguage]
      exact hsat
  | @falsum d =>
    have heq : (FOFormula.falsum : FOFormula A d).extLanguage = 0 := by
      ext u
      simp [mem_extLanguage_iff]
    rw [heq]
    exact Cslib.Language.IsRegular.zero
  | imp φ ψ ih₁ ih₂ =>
    rw [usesPreds_imp] at hφ
    have hreg := (isRegular_validStructureLang A _).inf
      ((ih₁ hφ.1).compl.add (ih₂ hφ.2))
    refine (congrArg Language.IsRegular (Set.ext fun u ↦ ?_)).mp hreg
    change (u ∈ validStructureLang A _ ∧ (u ∉ φ.extLanguage ∨ u ∈ ψ.extLanguage)) ↔
      u ∈ (φ.imp ψ).extLanguage
    rw [mem_validStructureLang, isValidStructure_iff, mem_extLanguage_iff (φ := φ.imp ψ)]
    constructor
    · rintro ⟨⟨pos, hpos⟩, hnot | hψ⟩
      · refine ⟨pos, hpos, (realize_imp ..).mpr fun hφsat ↦
          (hnot (mem_extLanguage_iff.mpr ⟨pos, hpos, hφsat⟩)).elim⟩
      · obtain ⟨pos', hpos', hψsat⟩ := mem_extLanguage_iff.mp hψ
        have heq : pos' = pos := marks_unique hpos' hpos
        rw [heq] at hψsat
        exact ⟨pos, hpos, (realize_imp ..).mpr fun _ ↦ hψsat⟩
    · rintro ⟨pos, hpos, himp⟩
      rw [realize_imp] at himp
      refine ⟨⟨pos, hpos⟩, ?_⟩
      by_cases hφu : u ∈ φ.extLanguage
      · right
        obtain ⟨pos', hpos', hφsat⟩ := mem_extLanguage_iff.mp hφu
        have heq : pos' = pos := marks_unique hpos' hpos
        rw [heq] at hφsat
        exact mem_extLanguage_iff.mpr ⟨pos, hpos, himp hφsat⟩
      · exact Or.inl hφu
  | ex φ ih =>
    rw [usesPreds_ex] at hφ
    have hmap := Cslib.Language.IsRegular.map dropLastVar (ih hφ)
    refine (congrArg Language.IsRegular (Set.ext fun u' ↦ ?_)).mp hmap
    change (∃ u ∈ φ.extLanguage, u.map dropLastVar = u') ↔ u' ∈ φ.ex.extLanguage
    simp only [mem_extLanguage_iff, realize_ex]
    constructor
    · rintro ⟨u, ⟨pos, hpos, hsat⟩, rfl⟩
      refine ⟨fun j ↦ (pos j.castSucc).cast (List.length_map _).symm, fun i j ↦ ?_, ?_⟩
      · have hi : i.val < u.length := by simpa using i.isLt
        have hdrop : j ∈ ((u.map dropLastVar)[i]).2 ↔ j.castSucc ∈ u[i.val].2 := by
          simp [dropLastVar]
        rw [hdrop]
        have := hpos ⟨i.val, hi⟩ j.castSucc
        simpa [Fin.ext_iff] using this
      · have hfst : (u.map dropLastVar).map Prod.fst = u.map Prod.fst := by
          rw [List.map_map]
          rfl
        have hlen : (u.map Prod.fst).length = ((u.map dropLastVar).map Prod.fst).length :=
          congrArg List.length hfst.symm
        refine ⟨(pos (Fin.last _)).cast ((List.length_map _).symm.trans hlen), ?_⟩
        have hsnoc :
            Fin.snoc
              (fun j ↦ ((pos j.castSucc).cast (List.length_map _).symm).cast
                (List.length_map _).symm)
              ((pos (Fin.last _)).cast ((List.length_map _).symm.trans hlen)) =
            fun j ↦ ((pos j).cast (List.length_map _).symm).cast hlen := by
          funext j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        rw [hsnoc]
        have htr : ∀ (w₁ w₂ : List A) (hw : w₁ = w₂) (p : Fin _ → Fin w₁.length),
            φ.Realize w₁ p → φ.Realize w₂ (fun j ↦ (p j).cast (congrArg List.length hw)) := by
          intro w₁ w₂ hw p hp
          subst hw
          exact hp
        exact htr (u.map Prod.fst) ((u.map dropLastVar).map Prod.fst) hfst.symm
          (fun j ↦ (pos j).cast (List.length_map _).symm) hsat
    · rintro ⟨pos, hpos, i₀, hsat⟩
      let w := u'.map Prod.fst
      let posFull : Fin (_ + 1) → Fin w.length :=
        Fin.snoc (fun j ↦ (pos j).cast (List.length_map _).symm) i₀
      let u := tagWord w posFull
      refine ⟨u, ?_, ?_⟩
      · exact mem_extLanguage_iff.mp ((φ.tagWord_mem_extLanguage w posFull).mpr hsat)
      · apply List.ext_getElem
        · simp [u, w]
        · intro k h₁ h₂
          simp only [u, List.getElem_map, getElem_tagWord, dropLastVar]
          refine Prod.ext (by simp [w]) ?_
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, posFull, Fin.snoc_castSucc,
            Fin.val_cast]
          simpa [Fin.ext_iff] using (hpos ⟨k, h₂⟩ j).symm

/-- Every first-order sentence using only regular numerical predicates defines a regular
language over `A`. -/
theorem FOFormula.isRegular_language {φ : FOFormula A 0}
    (hφ : φ.UsesPreds (regNumPreds A)) : φ.language.IsRegular := by
  have hmap := Cslib.Language.IsRegular.map Prod.fst (φ.isRegular_extLanguage hφ)
  refine (congrArg Language.IsRegular (Set.ext fun w ↦ ?_)).mp hmap
  change (∃ u ∈ φ.extLanguage, u.map Prod.fst = w) ↔ w ∈ φ.language
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨pos, _, hsat⟩ := mem_extLanguage_iff.mp hu
    rw [mem_language]
    rwa [Subsingleton.elim (fun j : Fin 0 ↦ (pos j).cast (List.length_map _).symm) Fin.elim0] at
      hsat
  · intro hw
    refine ⟨tagWord w Fin.elim0, (φ.tagWord_mem_extLanguage w Fin.elim0).mpr (mem_language.mp hw),
      map_fst_tagWord w Fin.elim0⟩

/-- Section 1.1 inclusion (`main.tex:75`): `FO[Reg] ⊆ Reg ∩ FO[𝒩]`. -/
theorem foLang_reg_subset (A : Type u) :
    FOLang A (regNumPreds A) ⊆ {L | L.IsRegular} ∩ FOLang A allNumPreds := by
  intro L hL
  obtain ⟨φ, hφ, rfl⟩ := mem_foLang_iff.mp hL
  exact ⟨φ.isRegular_language hφ, mem_foLang_iff.mpr ⟨φ, φ.usesPreds_allNumPreds, rfl⟩⟩

/-- `Σ_k[Reg] ⊆ Σ_k[𝒩] ∩ Reg` for every `k : ℕ`. -/
theorem sigmaLang_reg_subset (A : Type u) (k : ℕ) :
    SigmaLang A (regNumPreds A) k ⊆ SigmaLang A allNumPreds k ∩ {L | L.IsRegular} := by
  intro L hL
  obtain ⟨φ, hsig, hφ, rfl⟩ := mem_sigmaLang_iff.mp hL
  exact ⟨mem_sigmaLang_iff.mpr ⟨φ, hsig, φ.usesPreds_allNumPreds, rfl⟩, φ.isRegular_language hφ⟩

/-- `Π_k[Reg] ⊆ Π_k[𝒩] ∩ Reg` for every `k : ℕ`. -/
theorem piLang_reg_subset (A : Type u) (k : ℕ) :
    PiLang A (regNumPreds A) k ⊆ PiLang A allNumPreds k ∩ {L | L.IsRegular} := by
  intro L hL
  obtain ⟨φ, hpi, hφ, rfl⟩ := mem_piLang_iff.mp hL
  exact ⟨mem_piLang_iff.mpr ⟨φ, hpi, φ.usesPreds_allNumPreds, rfl⟩, φ.isRegular_language hφ⟩

/-- `BΣ_k[Reg] ⊆ BΣ_k[𝒩] ∩ Reg` for every `k : ℕ`. -/
theorem bSigmaLang_reg_subset (A : Type u) (k : ℕ) :
    BSigmaLang A (regNumPreds A) k ⊆ BSigmaLang A allNumPreds k ∩ {L | L.IsRegular} := by
  rw [bSigmaLang_eq, bSigmaLang_eq]
  refine Set.subset_inter (booleanClosure_mono (fun L hL ↦ (sigmaLang_reg_subset A k hL).1)) ?_
  exact booleanClosure_subset_of_closed (fun L hL ↦ (sigmaLang_reg_subset A k hL).2)
    Cslib.Language.IsRegular.zero
    (fun _ h ↦ h.compl)
    (fun _ h₁ _ h₂ ↦ h₁.inf h₂)

/-! ### The ceiling numerical predicate `R_a^L` and its NFA construction (`main.tex:139-182`) -/

/-- The numerical predicate `R_a^L(x)` defined in Section 3 (`main.tex:139-141`):
`(i₁, ..., i_d; n) ⊨ R_a^L(x)` iff there exists `v ∈ L` with `|v| = n` and `v(i_j) = a_j`
for all `j : Fin d`. -/
def ceilingPred (L : Language A) {d : ℕ} (a : Fin d → A) : NumPred d :=
  fun n pos ↦ ∃ (v : List A) (hv : v.length = n), v ∈ L ∧
    ∀ j : Fin d, v[(pos j).cast hv.symm] = a j

/-- Membership characterization for `ceilingPred`. -/
theorem ceilingPred_iff {L : Language A} {d : ℕ} {a : Fin d → A} {n : ℕ}
    {pos : Fin d → Fin n} :
    ceilingPred L a n pos ↔
      ∃ (v : List A) (hv : v.length = n), v ∈ L ∧
        ∀ j : Fin d, v[(pos j).cast hv.symm] = a j :=
  Iff.rfl

/-- Monotonicity of `ceilingPred` in `L`. -/
theorem ceilingPred_mono {L₁ L₂ : Language A} (hL : L₁ ≤ L₂) {d : ℕ} (a : Fin d → A)
    {n : ℕ} {pos : Fin d → Fin n} (h : ceilingPred L₁ a n pos) :
    ceilingPred L₂ a n pos := by
  obtain ⟨v, hv, hvL, hva⟩ := h
  exact ⟨v, hv, hL hvL, hva⟩

/-- The nondeterministic automaton `𝒜` over `A × Finset (Fin d)` constructed in the proof of
Proposition 1(4) (`main.tex:172-182`) from a DFA `M` recognizing `L` and a letter tuple
`a : Fin d → A`: each transition `q --c--> q'` of `M` yields transitions `q --(b, S)--> q'`
for every `b : A` and every `S ⊆ {j | a j = c}`. -/
private def ceilingNFA {σ : Type} (M : DFA A σ) {d : ℕ} (a : Fin d → A) :
    NFA (A × Finset (Fin d)) σ where
  step q e := {q' | ∃ c : A, M.step q c = q' ∧ ∀ j ∈ e.2, a j = c}
  start := {M.start}
  accept := M.accept

/-- Exact characterization of `evalFrom` for `ceilingNFA M a`: a state `q'` is reachable from `q`
along `u : List (A × Finset (Fin d))` iff there is a word `v : List A` of the same length taking
`q` to `q'` in `M` whose letter at each position matches every variable tagged there. -/
private theorem mem_evalFrom_ceilingNFA_iff {σ : Type} (M : DFA A σ) {d : ℕ} (a : Fin d → A) :
    ∀ (u : List (A × Finset (Fin d))) (q q' : σ),
      q' ∈ (ceilingNFA M a).evalFrom {q} u ↔
        ∃ (v : List A) (hv : v.length = u.length),
          M.evalFrom q v = q' ∧
          ∀ (i : Fin u.length) (j : Fin d), j ∈ u[i].2 → v[i.cast hv.symm] = a j := by
  intro u
  induction u with
  | nil =>
    intro q q'
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl, fun i _ _ ↦ i.elim0⟩
    · rintro ⟨v, hv, hval, _⟩
      obtain rfl : v = [] := List.eq_nil_of_length_eq_zero hv
      simpa using hval.symm
  | cons e u ih =>
    intro q q'
    rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨q₁, hstep, hrun⟩
      simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left] at hstep
      obtain ⟨c, hMc, hca⟩ := hstep
      obtain ⟨v, hv, hMv, hmatch⟩ := (ih q₁ q').mp hrun
      refine ⟨c :: v, by simp [hv], by simp [DFA.evalFrom_cons, hMc, hMv], fun i j ↦ ?_⟩
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro hj
        exact (hca j hj).symm
      · intro hj
        exact hmatch i' j hj
    · rintro ⟨v, hv, hMv, hmatch⟩
      cases v with
      | nil => simp at hv
      | cons c v =>
        have hv' : v.length = u.length := Nat.succ.inj hv
        refine ⟨M.step q c, ?_, ?_⟩
        · simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left]
          refine ⟨c, rfl, fun j hj ↦ ?_⟩
          exact (hmatch 0 j hj).symm
        · refine (ih (M.step q c) q').mpr ⟨v, hv', ?_, fun i' j hj ↦ ?_⟩
          · simpa [DFA.evalFrom_cons] using hMv
          · exact hmatch i'.succ j hj

/-- Proposition 1(4) core automaton lemma (`main.tex:172-182`): if `L` is regular, then the
ceiling numerical predicate `R_a^L` is a regular numerical predicate over `A`. -/
theorem isRegular_ceilingPred {L : Language A} (hL : L.IsRegular) {d : ℕ} (a : Fin d → A) :
    (ceilingPred L a).IsRegular A := by
  rw [NumPred.isRegular_iff]
  obtain ⟨σ, hfin, M, rfl⟩ := hL
  have hNFA : (ceilingNFA M a).accepts.IsRegular :=
    ⟨Set σ, inferInstance, (ceilingNFA M a).toDFA, NFA.toDFA_correct⟩
  have hreg : (validStructureLang A d ⊓ (ceilingNFA M a).accepts).IsRegular :=
    (isRegular_validStructureLang A d).inf hNFA
  refine (congrArg Language.IsRegular (Set.ext fun u ↦ ?_)).mp hreg
  change (u ∈ validStructureLang A d ∧ u ∈ (ceilingNFA M a).accepts) ↔
    u ∈ (ceilingPred M.accepts a).toLanguage A
  rw [mem_validStructureLang, isValidStructure_iff, NumPred.mem_toLanguage_iff]
  simp only [ceilingPred_iff]
  constructor
  · rintro ⟨⟨pos, hpos⟩, hacc⟩
    rw [NFA.mem_accepts] at hacc
    obtain ⟨q', hq'acc, hq'run⟩ := hacc
    obtain ⟨v, hv, hMv, hmatch⟩ := (mem_evalFrom_ceilingNFA_iff M a u M.start q').mp hq'run
    refine ⟨pos, hpos, v, hv, ?_, fun j ↦ ?_⟩
    · rw [DFA.mem_accepts, DFA.eval, hMv]
      exact hq'acc
    · exact hmatch (pos j) j ((hpos (pos j) j).mpr rfl)
  · rintro ⟨pos, hpos, v, hv, hvacc, hva⟩
    refine ⟨⟨pos, hpos⟩, ?_⟩
    rw [NFA.mem_accepts]
    refine ⟨M.eval v, hvacc, (mem_evalFrom_ceilingNFA_iff M a u M.start (M.eval v)).mpr ?_⟩
    refine ⟨v, hv, rfl, fun i j hj ↦ ?_⟩
    have hpi : pos j = i := (hpos i j).mp hj
    subst hpi
    exact hva j

end Papers.arxiv_2208_10480
