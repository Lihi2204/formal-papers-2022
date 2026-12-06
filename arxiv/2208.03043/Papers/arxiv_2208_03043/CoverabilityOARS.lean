module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.PDR
import Mathlib.Data.Finset.Max

/-!
# Coverability CNF-OARS and `PDRStep` Simulation for Monotonic Feared Predicates

Formalization of the coverability CNF-OARS data structure (`CL(Fᵢ)` consisting of negated-`GEQ_b`
clauses), Dickson's-lemma well-foundedness for ascending chains of upward-closed marking-set tuples
`TupleUpperRel`, and `PDRStep` simulation (`CoverRun`) used by the concrete coverability PDR
algorithm (`main.tex:723-960`) of Nicolas Amat, Silvano Dal Zilio, and Thomas Hujsa, *"Property
Directed Reachability for Generalized Petri Nets"* (`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.UpperRel`, `Papers.arxiv_2208_03043.TupleUpperRel`: well-founded
  strict upward growth relations on upward-closed marking sets and `k`-tuples in `ℕ^P`.
- `Papers.arxiv_2208_03043.CoverCNFOARS`: CNF clause-set OARS `(F₀, CL(F₁), …, CL(F_{k+1}))`
  whose clauses have the coverability form `¬𝔽` and `¬GEQ_b` (`main.tex:948-956`).
- `Papers.arxiv_2208_03043.CoverRun`: concrete run state pairing `CoverCNFOARS` with an exact
  `PDRStep` trace and the invariant `clauses i ⊆ Ustar`.

## Main results

- `Papers.arxiv_2208_03043.wellFounded_upperRel`,
  `Papers.arxiv_2208_03043.wellFounded_tupleUpperRel`: well-foundedness via Dickson's lemma
  (`Pi.wellQuasiOrderedLE`).
- `Papers.arxiv_2208_03043.CoverCNFOARS.propagateClauses_clauses_eq_of_sem_eq`: semantic frame
  equality after `propagateClauses` yields syntactic clause equality `CL(Fᵢ) = CL(F_{i+1})`.
-/

public section

namespace Papers.arxiv_2208_03043

universe u v

/-! ### Dickson's Lemma Well-Foundedness for Upward-Closed Frame Chains -/

section DicksonWF

variable {P : Type u}

private theorem exists_seq_of_not_acc {α : Type*} {r : α → α → Prop} {a : α}
    (ha : ¬Acc r a) : ∃ f : ℕ → α, f 0 = a ∧ ∀ n, r (f (n + 1)) (f n) := by
  have hstep : ∀ x, ¬Acc r x → ∃ y, r y x ∧ ¬Acc r y := by
    intro x hx
    by_contra hno
    push Not at hno
    exact hx ⟨x, hno⟩
  let g : ℕ → { x : α // ¬Acc r x } :=
    Nat.rec ⟨a, ha⟩ (fun _ cur ↦
      let h := hstep cur.1 cur.2
      ⟨h.choose, h.choose_spec.2⟩)
  refine ⟨fun n ↦ (g n).1, rfl, fun n ↦ (hstep (g n).1 (g n).2).choose_spec.1⟩

/-- Strict upward inclusion relation on upward-closed subsets of `ℕ^P`: `V` extends `U`. -/
def UpperRel (V U : Set (Marking P)) : Prop :=
  IsUpperSet U ∧ IsUpperSet V ∧ U ⊂ V

theorem upperRel_iff {V U : Set (Marking P)} :
    UpperRel V U ↔ IsUpperSet U ∧ IsUpperSet V ∧ U ⊂ V := Iff.rfl

/-- By Dickson's lemma (`Pi.wellQuasiOrderedLE`), every strictly ascending chain of upward-closed
marking sets over finite `P` is finite (`UpperRel` is well-founded). -/
theorem wellFounded_upperRel [Finite P] : WellFounded (UpperRel (P := P)) := by
  refine WellFounded.intro fun a ↦ ?_
  by_contra ha
  obtain ⟨f, _, hf⟩ := exists_seq_of_not_acc ha
  have hup : ∀ n, IsUpperSet (f n) := fun n ↦ (hf n).1
  have hmono : ∀ i j, i ≤ j → f i ⊆ f j := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact ih.trans (hf (i + d)).2.2.subset
  have hex : ∀ n, ∃ x, x ∈ f (n + 1) ∧ x ∉ f n :=
    fun n ↦ Set.exists_of_ssubset (hf n).2.2
  choose x hx_in hx_out using hex
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := Marking P)) x
  have hmem_j : x i ∈ f j := hmono (i + 1) j (Nat.succ_le_of_lt hij) (hx_in i)
  exact hx_out j (hup j hle hmem_j)

/-- Componentwise strict growth on `k`-tuples of upward-closed subsets of `ℕ^P`. -/
def TupleUpperRel (k : ℕ) (V U : Fin k → Set (Marking P)) : Prop :=
  (∀ i, IsUpperSet (U i) ∧ IsUpperSet (V i)) ∧ (∀ i, U i ⊆ V i) ∧ ∃ i, U i ⊂ V i

theorem tupleUpperRel_iff {k : ℕ} {V U : Fin k → Set (Marking P)} :
    TupleUpperRel k V U ↔
      (∀ i, IsUpperSet (U i) ∧ IsUpperSet (V i)) ∧ (∀ i, U i ⊆ V i) ∧ ∃ i, U i ⊂ V i :=
  Iff.rfl

/-- By Dickson's lemma and pigeonhole on `Fin k`, `TupleUpperRel k` is well-founded. -/
theorem wellFounded_tupleUpperRel [Finite P] (k : ℕ) :
    WellFounded (TupleUpperRel (P := P) k) := by
  refine WellFounded.intro fun a ↦ ?_
  by_contra ha
  obtain ⟨f, _, hf⟩ := exists_seq_of_not_acc ha
  have hup : ∀ n i, IsUpperSet (f n i) := fun n i ↦ ((hf n).1 i).1
  have hsub : ∀ m n, m ≤ n → ∀ i, f m i ⊆ f n i := by
    intro m n hmn i
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact ih.trans ((hf (m + d)).2.1 i)
  have hidx : ∀ n, ∃ i : Fin k, f n i ⊂ f (n + 1) i := fun n ↦ (hf n).2.2
  choose idx hidx_ss using hidx
  have hex_inf : ∃ i₀ : Fin k, ∀ N : ℕ, ∃ n ≥ N, idx n = i₀ := by
    by_contra hno
    push Not at hno
    choose bound hbound using hno
    let Nmax := Finset.univ.sup bound
    have hne : ∀ i : Fin k, idx Nmax ≠ i :=
      fun i ↦ hbound i Nmax (Finset.le_sup (f := bound) (Finset.mem_univ i))
    exact hne (idx Nmax) rfl
  obtain ⟨i₀, hi₀⟩ := hex_inf
  let g : ℕ → ℕ :=
    Nat.rec (hi₀ 0).choose (fun _ cur ↦ (hi₀ (cur + 1)).choose)
  have hg_lt : ∀ r, g r < g (r + 1) :=
    fun r ↦ Nat.lt_of_succ_le (hi₀ (g r + 1)).choose_spec.1
  have hg_idx : ∀ r, idx (g r) = i₀ := by
    intro r
    cases r with
    | zero => exact (hi₀ 0).choose_spec.2
    | succ r => exact (hi₀ (g r + 1)).choose_spec.2
  have hchain : ∀ r, UpperRel (f (g (r + 1)) i₀) (f (g r) i₀) := by
    intro r
    refine ⟨hup (g r) i₀, hup (g (r + 1)) i₀, ?_⟩
    have h1 : f (g r) i₀ ⊂ f (g r + 1) i₀ := by
      rw [← hg_idx r]
      exact hidx_ss (g r)
    have h2 : f (g r + 1) i₀ ⊆ f (g (r + 1)) i₀ := hsub (g r + 1) (g (r + 1)) (hg_lt r) i₀
    exact ssubset_of_ssubset_of_subset h1 h2
  have hacc := wellFounded_upperRel.apply (f (g 0) i₀)
  have hnot_acc : ¬Acc (UpperRel (P := P)) (f (g 0) i₀) := by
    intro hacc'
    have hcontra : ∀ (x : Set (Marking P)), Acc (UpperRel (P := P)) x →
        ∀ r, f (g r) i₀ = x → False := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro r hrx
        subst hrx
        exact ih (f (g (r + 1)) i₀) (hchain r) (r + 1) rfl
    exact hcontra _ hacc' 0 rfl
  exact hnot_acc hacc

end DicksonWF

/-! ### Coverability CNF-OARS (`main.tex:723-740`, `948-960`) -/

section CoverabilityOARS

variable {P : Type u} {T : Type v}

/-- Formula for a set of negated-`GEQ_b` coverability clauses conjoined with `¬𝔽`. -/
noncomputable def coverFrameFormula [Fintype P]
    (fearedPred : LIAFormula P) (bs : Finset (Marking P)) : LIAFormula P :=
  fearedPred.not.and
    (QFLIAFormula.conjList (bs.toList.map fun b ↦ (geqFormula b).not)).toLIA

theorem models_coverFrameFormula [Fintype P] (fearedPred : LIAFormula P) (bs : Finset (Marking P))
    (m : Marking P) :
    (coverFrameFormula fearedPred bs).models m ↔
      ¬fearedPred.models m ∧ ∀ b ∈ bs, ¬(b ≤ m) := by
  simp only [coverFrameFormula, BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
    BoundedLIAFormula.models_toLIA, QFLIAFormula.models_conjList]
  constructor
  · rintro ⟨hF, hbs⟩
    refine ⟨hF, fun b hb hle ↦ ?_⟩
    have hmem : (geqFormula b).not ∈ bs.toList.map (fun b ↦ (geqFormula b).not) :=
      List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩
    have hnb := hbs _ hmem
    simp only [QFLIAFormula.models_not, models_geqFormula] at hnb
    exact hnb hle
  · rintro ⟨hF, hbs⟩
    refine ⟨hF, fun φ hφ ↦ ?_⟩
    rcases List.mem_map.mp hφ with ⟨b, hb, rfl⟩
    simp only [QFLIAFormula.models_not, models_geqFormula]
    exact hbs b (Finset.mem_toList.mp hb)

theorem isUpperSet_compl_coverFrameFormula [Fintype P] {fearedPred : LIAFormula P}
    (hmono : IsMonotonic fearedPred) (bs : Finset (Marking P)) :
    IsUpperSet (coverFrameFormula fearedPred bs).semᶜ := by
  intro m₁ m₂ hle hm₁ hm₂
  apply hm₁
  rw [BoundedLIAFormula.mem_sem_iff, models_coverFrameFormula] at hm₂ ⊢
  refine ⟨fun hF ↦ hm₂.1 ((isMonotonic_iff_le fearedPred).mp hmono m₁ m₂ hle hF),
    fun b hb hb1 ↦ hm₂.2 b hb (le_trans hb1 hle)⟩

/-- Concrete CNF-OARS `(F₀, CL(F₁), …, CL(F_{k+1}))` whose positive frames use coverability
blocking clauses `¬GEQ_b` (`b ∈ clauses i`) together with `¬𝔽` (`main.tex:735-740`, `948-960`). -/
structure CoverCNFOARS [Fintype P] (N : PetriNet P T) (initPred fearedPred : LIAFormula P)
    (k : ℕ) where
  /-- Blocking marking sets `B₁, …, B_{k+1}` representing clauses `¬GEQ_b`. -/
  clauses : Fin (k + 1) → Finset (Marking P)
  /-- Syntactic clause inclusion `B_{i+1} ⊆ Bᵢ` (`main.tex:738-740`). -/
  clauses_anti : ∀ i : Fin k, clauses i.succ ⊆ clauses i.castSucc
  /-- Initial safety `𝕀 ∧ 𝔽` is unsat. -/
  init_safe : (initPred.and fearedPred).Unsat
  /-- Initial containment `𝕀 ⊆ F₁`. -/
  init_le_one : ∀ m₀, initPred.models m₀ → ¬fearedPred.models m₀ ∧ ∀ b ∈ clauses 0, ¬(b ≤ m₀)
  /-- Initial consecution `F₀ ∧ T → F₁'`. -/
  init_consec : ∀ m₀ m₁, initPred.models m₀ → (m₀ = m₁ ∨ N.toLTS.UnlabelledTr m₀ m₁) →
    ¬fearedPred.models m₁ ∧ ∀ b ∈ clauses 0, ¬(b ≤ m₁)
  /-- Consecution `Fᵢ ∧ T → F_{i+1}'` for `1 ≤ i ≤ k`. -/
  consec : ∀ i : Fin k, ∀ m m',
    (¬fearedPred.models m ∧ ∀ b ∈ clauses i.castSucc, ¬(b ≤ m)) →
    (m = m' ∨ N.toLTS.UnlabelledTr m m') →
    (¬fearedPred.models m' ∧ ∀ b ∈ clauses i.succ, ¬(b ≤ m'))

namespace CoverCNFOARS

variable [Fintype P] {N : PetriNet P T} {initPred fearedPred : LIAFormula P} {k : ℕ}

/-- Positive frame predicate `F_{i+1}` (`0 ≤ i ≤ k`). -/
noncomputable def posFormula (C : CoverCNFOARS N initPred fearedPred k) (i : Fin (k + 1)) :
    LIAFormula P :=
  coverFrameFormula fearedPred (C.clauses i)

theorem posFormula_def (C : CoverCNFOARS N initPred fearedPred k) (i : Fin (k + 1)) :
    C.posFormula i = coverFrameFormula fearedPred (C.clauses i) := by rfl

/-- Frame predicate `Fⱼ` for `0 ≤ j ≤ k + 1` (`F₀ = 𝕀`, `F_{i+1} = C.posFormula i`). -/
noncomputable def frameFormula (C : CoverCNFOARS N initPred fearedPred k) :
    Fin (k + 2) → LIAFormula P :=
  Fin.cons initPred C.posFormula

@[simp]
theorem frameFormula_zero (C : CoverCNFOARS N initPred fearedPred k) :
    C.frameFormula 0 = initPred := by rfl

@[simp]
theorem frameFormula_succ (C : CoverCNFOARS N initPred fearedPred k) (i : Fin (k + 1)) :
    C.frameFormula i.succ = C.posFormula i := by rfl

/-- Embed `CoverCNFOARS` into `OARS` (`PDR.lean`). -/
noncomputable def toOARS [Fintype T] (C : CoverCNFOARS N initPred fearedPred k) :
    OARS N initPred fearedPred (k + 1) where
  frames := C.frameFormula
  mono := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hcs : (0 : Fin (k + 1)).castSucc = 0 := rfl
      rw [hcs, frameFormula_zero, frameFormula_succ, posFormula, BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        models_coverFrameFormula] at h
      exact h.2 (C.init_le_one m h.1)
    · have hsc : j.succ.castSucc = j.castSucc.succ := rfl
      rw [hsc, frameFormula_succ, frameFormula_succ, posFormula, posFormula,
        BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        models_coverFrameFormula] at h
      exact h.2 ⟨h.1.1, fun b hb ↦ h.1.2 b (C.clauses_anti j hb)⟩
  init_le := by
    rw [frameFormula_zero, BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
    exact h.2 h.1
  safe := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [frameFormula_zero]
      exact C.init_safe
    · rw [frameFormula_succ, posFormula, BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, models_coverFrameFormula] at h
      exact h.1.1 h.2
  consec := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hcs : (0 : Fin (k + 1)).castSucc = 0 := rfl
      rw [hcs, frameFormula_zero, frameFormula_succ, posFormula,
        BoundedLIAFormula.unsat_pair_iff]
      intro m m' h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        BoundedLIAFormula.models_toLIA, models_transFormula, models_coverFrameFormula] at h
      exact h.2 (C.init_consec m m' h.1.1 h.1.2)
    · have hsc : j.succ.castSucc = j.castSucc.succ := rfl
      rw [hsc, frameFormula_succ, frameFormula_succ, posFormula, posFormula,
        BoundedLIAFormula.unsat_pair_iff]
      intro m m' h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        BoundedLIAFormula.models_toLIA, models_transFormula, models_coverFrameFormula] at h
      exact h.2 (C.consec j m m' h.1.1 h.1.2)

theorem frame_mono_le [Finite T] (C : CoverCNFOARS N initPred fearedPred k) {i j : Fin (k + 2)}
    (hij : i ≤ j) {m : Marking P} (hm : (C.frameFormula i).models m) :
    (C.frameFormula j).models m := by
  let := Fintype.ofFinite T
  exact C.toOARS.mono_le hij hm

theorem frame_safe [Finite T] (C : CoverCNFOARS N initPred fearedPred k) (i : Fin (k + 2))
    {m : Marking P} (hm : (C.frameFormula i).models m) : ¬fearedPred.models m := by
  let := Fintype.ofFinite T
  exact C.toOARS.safe_models i hm

theorem frame_consec [Finite T] (C : CoverCNFOARS N initPred fearedPred k) (i : Fin (k + 1))
    {m m' : Marking P} (hm : (C.frameFormula i.castSucc).models m)
    (htr : m = m' ∨ N.toLTS.UnlabelledTr m m') :
    (C.frameFormula i.succ).models m' := by
  let := Fintype.ofFinite T
  have hu := (BoundedLIAFormula.unsat_pair_iff _).mp (C.toOARS.consec i) m m'
  simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
    BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
    BoundedLIAFormula.models_toLIA, models_transFormula] at hu
  by_contra hnot
  exact hu ⟨⟨hm, htr⟩, hnot⟩

/-- Frame convergence `CL(Fᵢ) = CL(F_{i+1})` yields a Certificate of Invariance for `ℙ = ¬𝔽`. -/
theorem certificate_of_clauses_eq [Fintype T] (C : CoverCNFOARS N initPred fearedPred k) (i : Fin k)
    (heq : C.clauses i.castSucc = C.clauses i.succ) {m₀ : Marking P}
    (hm₀ : initPred.models m₀) :
    IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not (C.posFormula i.castSucc) ∧
      IsInvariant ⟨N, m₀⟩ fearedPred.not := by
  have hsem : (C.toOARS.frames i.succ.castSucc).sem = (C.toOARS.frames i.succ.succ).sem := by
    have hsc : i.succ.castSucc = i.castSucc.succ := rfl
    change (C.frameFormula i.succ.castSucc).sem = (C.frameFormula i.succ.succ).sem
    rw [hsc, frameFormula_succ, frameFormula_succ, posFormula, posFormula, heq]
  exact C.toOARS.certificate_of_eq_frames i.succ hsem hm₀

/-- Initial depth-1 `CoverCNFOARS` (`F₀ = 𝕀`, `F₁ = ¬𝔽`, `B₁ = ∅`). -/
def initOARS [Fintype T] (N : PetriNet P T) (initPred fearedPred : LIAFormula P)
    (hunsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Unsat) :
    CoverCNFOARS N initPred fearedPred 0 where
  clauses := fun _ ↦ ∅
  clauses_anti := fun i ↦ Fin.elim0 i
  init_safe := by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and] at h
    have hu := (BoundedLIAFormula.unsat_pair_iff _).mp hunsat m m
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at hu
    exact hu ⟨⟨h.1, Or.inl trivial⟩, h.2⟩
  init_le_one := fun m₀ hm₀ ↦ ⟨fun hF ↦ by
    have hu := (BoundedLIAFormula.unsat_pair_iff _).mp hunsat m₀ m₀
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at hu
    exact hu ⟨⟨hm₀, Or.inl trivial⟩, hF⟩, fun _ h ↦ by cases h⟩
  init_consec := fun m₀ m₁ hm₀ htr ↦ ⟨fun hF ↦ by
    have hu := (BoundedLIAFormula.unsat_pair_iff _).mp hunsat m₀ m₁
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at hu
    exact hu ⟨⟨hm₀, htr⟩, hF⟩, fun _ h ↦ by cases h⟩
  consec := fun i ↦ Fin.elim0 i

/-- Clause strengthening (`proc:generate_clause`): inserts `b` (blocking `GEQ_b`) into frames
`F₁, …, F_{min(i+1, k+1)}`. -/
noncomputable def strengthenFrame [Fintype T] (C : CoverCNFOARS N initPred fearedPred k)
    (i : Fin (k + 2)) (b : Marking P)
    (hinitB : ∀ m₀, initPred.models m₀ → ¬(b ≤ m₀))
    (hrelInd : ∀ m m', (C.frameFormula i).models m → ¬(b ≤ m) →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m')) :
    CoverCNFOARS N initPred fearedPred k where
  clauses := fun j ↦ if j.val ≤ i.val then insert b (C.clauses j) else C.clauses j
  clauses_anti := fun j c hc ↦ by
    by_cases h1 : j.succ.val ≤ i.val
    · have h0 : j.castSucc.val ≤ i.val := by
        simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      simp only [h1, ↓reduceIte, Finset.mem_insert] at hc
      simp only [h0, ↓reduceIte, Finset.mem_insert]
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (C.clauses_anti j hc)
    · simp only [h1, ↓reduceIte] at hc
      split_ifs with h0
      · exact Finset.mem_insert_of_mem (C.clauses_anti j hc)
      · exact C.clauses_anti j hc
  init_safe := C.init_safe
  init_le_one := fun m₀ hm₀ ↦ by
    refine ⟨(C.init_le_one m₀ hm₀).1, fun c hc ↦ ?_⟩
    split_ifs at hc with h0
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hinitB m₀ hm₀
      · exact (C.init_le_one m₀ hm₀).2 c hc
    · exact (C.init_le_one m₀ hm₀).2 c hc
  init_consec := fun m₀ m₁ hm₀ htr ↦ by
    refine ⟨(C.init_consec m₀ m₁ hm₀ htr).1, fun c hc ↦ ?_⟩
    split_ifs at hc with h0
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hrelInd m₀ m₁ (C.frame_mono_le (Fin.zero_le i) hm₀) (hinitB m₀ hm₀) htr
      · exact (C.init_consec m₀ m₁ hm₀ htr).2 c hc
    · exact (C.init_consec m₀ m₁ hm₀ htr).2 c hc
  consec := fun j m m' hm htr ↦ by
    have hm_old : ¬fearedPred.models m ∧ ∀ c ∈ C.clauses j.castSucc, ¬(c ≤ m) := by
      refine ⟨hm.1, fun c hc ↦ hm.2 c ?_⟩
      split_ifs
      · exact Finset.mem_insert_of_mem hc
      · exact hc
    have hm'_old := C.consec j m m' hm_old htr
    refine ⟨hm'_old.1, fun c₀ hc₀ ↦ ?_⟩
    by_cases hj1 : j.succ.val ≤ i.val
    · have hj0 : j.castSucc.val ≤ i.val := by
        simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      simp only [hj1, ↓reduceIte, Finset.mem_insert] at hc₀
      rcases hc₀ with hceq | hc₀
      · have hbm : ¬(b ≤ m) := hm.2 b (by
          simp only [hj0, ↓reduceIte]; exact Finset.mem_insert_self _ _)
        have hji : j.castSucc.succ ≤ i := Fin.le_def.mpr hj1
        have hm_i : (C.frameFormula i).models m := by
          apply C.frame_mono_le hji
          rw [frameFormula_succ, posFormula, models_coverFrameFormula]
          exact hm_old
        exact hceq ▸ hrelInd m m' hm_i hbm htr
      · exact hm'_old.2 c₀ hc₀
    · simp only [hj1, ↓reduceIte] at hc₀
      exact hm'_old.2 c₀ hc₀

theorem strengthenFrame_sem_subset [Fintype T] (C : CoverCNFOARS N initPred fearedPred k)
    (i : Fin (k + 2)) (b : Marking P)
    (hinitB : ∀ m₀, initPred.models m₀ → ¬(b ≤ m₀))
    (hrelInd : ∀ m m', (C.frameFormula i).models m → ¬(b ≤ m) →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m'))
    (j : Fin (k + 2)) :
    ((C.strengthenFrame i b hinitB hrelInd).frameFormula j).sem ⊆ (C.frameFormula j).sem := by
  refine Fin.cases (fun _ hm ↦ hm) (fun l m hm ↦ ?_) j
  rw [BoundedLIAFormula.mem_sem_iff, frameFormula_succ, posFormula,
    models_coverFrameFormula] at hm ⊢
  refine ⟨hm.1, fun c hc ↦ hm.2 c ?_⟩
  simp only [strengthenFrame]
  split_ifs
  · exact Finset.mem_insert_of_mem hc
  · exact hc

theorem strengthenFrame_not_le_of_le [Fintype T] (C : CoverCNFOARS N initPred fearedPred k)
    (i : Fin (k + 2)) (b : Marking P)
    (hinitB : ∀ m₀, initPred.models m₀ → ¬(b ≤ m₀))
    (hrelInd : ∀ m m', (C.frameFormula i).models m → ¬(b ≤ m) →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m'))
    (j : Fin (k + 1)) (hj : j.val ≤ i.val) {m : Marking P}
    (hm : ((C.strengthenFrame i b hinitB hrelInd).posFormula j).models m) : ¬(b ≤ m) := by
  have hm' : ((C.strengthenFrame i b hinitB hrelInd).posFormula j).models m := hm
  rw [posFormula, models_coverFrameFormula] at hm'
  exact hm'.2 b (by simp [strengthenFrame, hj])

/-- Frame extension (`fun:prove`): appends `F_{k+2} = ¬𝔽` (`B_{k+2} = ∅`) once
`F_{k+1} ∧ T ∧ 𝔽'` is `unsat`. -/
def extendFrame (C : CoverCNFOARS N initPred fearedPred k)
    (hstrong : ∀ m m', (C.posFormula (Fin.last k)).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m') :
    CoverCNFOARS N initPred fearedPred (k + 1) where
  clauses := Fin.snoc C.clauses ∅
  clauses_anti := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcs : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
      rw [hcs, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact Finset.empty_subset _
    · have hsc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact C.clauses_anti j
  init_safe := C.init_safe
  init_le_one := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact C.init_le_one
  init_consec := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact C.init_consec
  consec := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcs : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
      rw [hcs, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      intro m m' hm htr
      refine ⟨hstrong m m' ?_ htr, fun _ h ↦ by cases h⟩
      rw [posFormula, models_coverFrameFormula]
      exact hm
    · have hsc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact C.consec j

/-- Propagate all consecutive clauses from level `i` into level `i + 1`
(`proc:propagate_clauses`, `main.tex:831-841`). -/
noncomputable def propagateStep (C : CoverCNFOARS N initPred fearedPred k) (i : Fin k) :
    CoverCNFOARS N initPred fearedPred k where
  clauses := fun j ↦ by
    classical
    exact if j = i.succ then
      C.clauses j ∪ (C.clauses i.castSucc).filter
        (fun b ↦ ∀ m m', (C.posFormula i.castSucc).models m →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m'))
    else C.clauses j
  clauses_anti := fun j b hb ↦ by
    classical
    by_cases hj1 : j.succ = i.succ
    · have hji : j = i := Fin.succ_injective k hj1
      subst hji
      have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt j.castSucc_lt_succ
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter] at hb
      simp only [hne, ↓reduceIte]
      rcases hb with hb | ⟨hb, _⟩
      · exact C.clauses_anti j hb
      · exact hb
    · simp only [hj1, ↓reduceIte] at hb
      split_ifs with hj0
      · exact Finset.mem_union_left _ (C.clauses_anti j hb)
      · exact C.clauses_anti j hb
  init_safe := C.init_safe
  init_le_one := by
    have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using C.init_le_one
  init_consec := by
    have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using C.init_consec
  consec := fun j m m' hm htr ↦ by
    classical
    have hm_old : ¬fearedPred.models m ∧ ∀ b ∈ C.clauses j.castSucc, ¬(b ≤ m) := by
      refine ⟨hm.1, fun b hb ↦ hm.2 b ?_⟩
      split_ifs with hj0
      · exact Finset.mem_union_left _ (hj0 ▸ hb)
      · exact hb
    have hm'_old := C.consec j m m' hm_old htr
    refine ⟨hm'_old.1, fun b hb ↦ ?_⟩
    by_cases hj1 : j.succ = i.succ
    · have hji : j = i := Fin.succ_injective k hj1
      subst hji
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter] at hb
      rcases hb with hb | ⟨_, hcon⟩
      · exact hm'_old.2 b hb
      · exact hcon m m' ((models_coverFrameFormula _ _ _).mpr hm_old) htr
    · simp only [hj1, ↓reduceIte] at hb
      exact hm'_old.2 b hb

theorem propagateStep_clauses_unchanged_of_le (C : CoverCNFOARS N initPred fearedPred k)
    (i : Fin k) (j : Fin (k + 1)) (hle : j.val ≤ i.val) :
    (C.propagateStep i).clauses j = C.clauses j := by
  have hne : j ≠ i.succ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_succ] at hv
    omega
  change (if j = i.succ then _ else C.clauses j) = C.clauses j
  exact ite_eq_right (fun h ↦ absurd h hne)

theorem propagateStep_clauses_eq_of_sem_eq (C : CoverCNFOARS N initPred fearedPred k)
    (i : Fin k)
    (heq : ((C.propagateStep i).posFormula i.castSucc).sem =
      ((C.propagateStep i).posFormula i.succ).sem) :
    (C.propagateStep i).clauses i.castSucc = (C.propagateStep i).clauses i.succ := by
  classical
  apply Finset.Subset.antisymm _ ((C.propagateStep i).clauses_anti i)
  intro b hb
  have hne : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
  simp only [propagateStep, hne, ↓reduceIte] at hb
  simp only [propagateStep, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
  right
  refine ⟨hb, fun m m' hm htr ↦ ?_⟩
  have hm' : ((C.propagateStep i).posFormula i.castSucc).models m := by
    simpa [posFormula, propagateStep, hne] using hm
  have hy : ((C.propagateStep i).posFormula i.succ).models m' := by
    have hcon := (C.propagateStep i).consec i m m'
      ((models_coverFrameFormula _ _ _).mp hm') htr
    exact (models_coverFrameFormula _ _ _).mpr hcon
  have hy' : m' ∈ ((C.propagateStep i).posFormula i.castSucc).sem := by
    rw [heq]
    exact (BoundedLIAFormula.mem_sem_iff _ m').mpr hy
  rw [BoundedLIAFormula.mem_sem_iff, posFormula, models_coverFrameFormula] at hy'
  exact hy'.2 b (by simpa [propagateStep, hne] using hb)

/-- Auxiliary recursion for `propagateClauses` over levels `0 .. n - 1`. -/
noncomputable def propagateClausesAux :
    (n : ℕ) → n ≤ k → CoverCNFOARS N initPred fearedPred k →
      CoverCNFOARS N initPred fearedPred k
  | 0, _, C => C
  | n + 1, hn, C =>
    let C₁ := propagateClausesAux n (Nat.le_of_succ_le hn) C
    C₁.propagateStep ⟨n, hn⟩

theorem propagateClausesAux_clauses_frozen
    (m n : ℕ) (hm : m ≤ k) (hn : n ≤ k) (hmn : m ≤ n)
    (C : CoverCNFOARS N initPred fearedPred k) (j : Fin (k + 1)) (hj : j.val ≤ m) :
    (propagateClausesAux n hn C).clauses j = (propagateClausesAux m hm C).clauses j := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ n ih =>
    by_cases hle : m ≤ n
    · have h1 := ih (Nat.le_of_succ_le hn) hle
      have h2 := propagateStep_clauses_unchanged_of_le
        (propagateClausesAux n (Nat.le_of_succ_le hn) C) ⟨n, hn⟩ j (by simp; omega)
      exact h2.trans h1
    · have hm_eq : m = n + 1 := by omega
      subst hm_eq
      rfl

/-- Full `propagateClauses` (`proc:propagate_clauses`, `main.tex:831-841`). -/
noncomputable def propagateClauses (C : CoverCNFOARS N initPred fearedPred k) :
    CoverCNFOARS N initPred fearedPred k :=
  propagateClausesAux k le_rfl C

theorem propagateClauses_clauses_eq_of_sem_eq (C : CoverCNFOARS N initPred fearedPred k)
    (i : Fin k)
    (heq : ((C.propagateClauses).posFormula i.castSucc).sem =
      ((C.propagateClauses).posFormula i.succ).sem) :
    (C.propagateClauses).clauses i.castSucc = (C.propagateClauses).clauses i.succ := by
  let Cmid := propagateClausesAux (i.val + 1) i.isLt C
  have hfreeze0 : (C.propagateClauses).clauses i.castSucc = Cmid.clauses i.castSucc :=
    propagateClausesAux_clauses_frozen (i.val + 1) k i.isLt le_rfl i.isLt C i.castSucc
      (by simp)
  have hfreeze1 : (C.propagateClauses).clauses i.succ = Cmid.clauses i.succ :=
    propagateClausesAux_clauses_frozen (i.val + 1) k i.isLt le_rfl i.isLt C i.succ
      (by simp)
  have hsem_eq : (Cmid.posFormula i.castSucc).sem = (Cmid.posFormula i.succ).sem := by
    simpa [posFormula, hfreeze0, hfreeze1] using heq
  rw [hfreeze0, hfreeze1]
  exact propagateStep_clauses_eq_of_sem_eq
    (propagateClausesAux i.val (Nat.le_of_lt i.isLt) C) i hsem_eq

end CoverCNFOARS

/-! ### `PDRStep` Execution Simulation (`CoverRun`) -/

variable [Fintype P] [Fintype T]

/-- Concrete run state pairing `CoverCNFOARS` with an exact `PDRStep` execution trace and the
stabilization invariant `clauses i ⊆ Ustar`. -/
structure CoverRun (N : PetriNet P T) (initPred fearedPred : LIAFormula P)
    (Ustar : Set (Marking P)) (k : ℕ) where
  /-- Current coverability CNF-OARS. -/
  oars : CoverCNFOARS N initPred fearedPred k
  /-- Concrete `PDRStep` frame formulas. -/
  frames : Fin (k + 2) → LIAFormula P
  /-- Accumulated proof-obligation formulas `obs`. -/
  obs : List (LIAFormula P)
  /-- Semantic equivalence between `frames` and `oars.frameFormula`. -/
  hsem : ∀ j : Fin (k + 2), (frames j).sem = (oars.frameFormula j).sem
  /-- Initial frame equals `initPred`. -/
  hzero : frames 0 = initPred
  /-- Every accumulated obligation reaches `fearedPred`. -/
  hobs : ∀ s ∈ obs, ReachesFeared N fearedPred s
  /-- Witnessed `PDRStep` execution trace from `.start`. -/
  hrun : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start
    (.running (k + 1) frames obs)
  /-- All blocking markings remain inside `Ustar`. -/
  hUstar : ∀ i : Fin (k + 1), ∀ b ∈ oars.clauses i, b ∈ Ustar

namespace CoverRun

variable {N : PetriNet P T} {initPred fearedPred : LIAFormula P} {Ustar : Set (Marking P)} {k : ℕ}

theorem init
    (hunsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Unsat) :
    Nonempty (CoverRun N initPred fearedPred Ustar 0) := by
  let frames₀ : Fin 2 → LIAFormula P := fun i ↦ if i.val = 0 then initPred else fearedPred.not
  refine ⟨{
    oars := CoverCNFOARS.initOARS N initPred fearedPred hunsat
    frames := frames₀
    obs := []
    hsem := fun j ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [frames₀]
      · rw [CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula]
        ext m
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simp [frames₀, BoundedLIAFormula.mem_sem_iff, models_coverFrameFormula,
          CoverCNFOARS.initOARS]
    hzero := by simp [frames₀]
    hobs := fun _ h ↦ by cases h
    hrun := Relation.ReflTransGen.single (PDRStep.initStart hunsat)
    hUstar := fun i b hb ↦ by cases hb }⟩

/-- Simulate `strengthen` (`PDRStep.strengthen`) while inserting blocking clause `¬GEQ_b`. -/
noncomputable def strengthen (R : CoverRun N initPred fearedPred Ustar k)
    (i : Fin (k + 2)) (b : Marking P) (hb_U : b ∈ Ustar)
    (hinitB : ∀ m₀, initPred.models m₀ → ¬(b ≤ m₀))
    (hrelInd : ∀ m m', (R.oars.frameFormula i).models m → ¬(b ≤ m) →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m')) :
    { R' : CoverRun N initPred fearedPred Ustar k //
      R'.oars = R.oars.strengthenFrame i b hinitB hrelInd ∧
      R'.obs = R.obs } := by
  let cl : LIAFormula P := (geqFormula b).not.toLIA
  have hcl_mod : ∀ m, cl.models m ↔ ¬(b ≤ m) := fun m ↦ by simp [cl, models_geqFormula]
  have hinitCl : ((R.frames 0).and cl.not).Unsat := by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      Classical.not_not, R.hzero, hcl_mod] at h
    exact hinitB m h.1 h.2
  have hrelCl :
      ((((R.frames i).and cl).onLeft.and (transFormula N).toLIA).and cl.onRight.not).Unsat := by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula, hcl_mod, Classical.not_not] at h
    have hm_oars : (R.oars.frameFormula i).models m := by
      have hm := (BoundedLIAFormula.mem_sem_iff (R.frames i) m).mpr h.1.1.1
      rw [R.hsem i, BoundedLIAFormula.mem_sem_iff] at hm
      exact hm
    exact hrelInd m m' hm_oars h.1.1.2 h.1.2 h.2
  have hstep : PDRStep N initPred fearedPred (.running (k + 1) R.frames R.obs)
      (.running (k + 1)
        (fun j ↦ if 1 ≤ j.val ∧ j.val ≤ i.val + 1 then (R.frames j).and cl else R.frames j)
        R.obs) :=
    PDRStep.strengthen i cl hinitCl hrelCl
  refine ⟨{
    oars := R.oars.strengthenFrame i b hinitB hrelInd
    frames := fun j ↦ if 1 ≤ j.val ∧ j.val ≤ i.val + 1 then (R.frames j).and cl else R.frames j
    obs := R.obs
    hsem := fun j ↦ by
      refine Fin.cases ?_ (fun l ↦ ?_) j
      · simp [R.hsem 0]
      · ext m
        have hm_sem : (R.frames l.succ).models m ↔ (R.oars.frameFormula l.succ).models m := by
          have := Set.ext_iff.mp (R.hsem l.succ) m
          simpa [BoundedLIAFormula.mem_sem_iff] using this
        have hcond : (1 ≤ l.succ.val ∧ l.succ.val ≤ i.val + 1) ↔ l.val ≤ i.val := by
          simp only [Fin.val_succ]
          omega
        by_cases hl : l.val ≤ i.val
        · have hl' : 1 ≤ l.succ.val ∧ l.succ.val ≤ i.val + 1 := hcond.mpr hl
          simp only [hl', and_self, ↓reduceIte, BoundedLIAFormula.mem_sem_iff,
            BoundedLIAFormula.models_and, hm_sem, CoverCNFOARS.frameFormula_succ,
            CoverCNFOARS.posFormula, models_coverFrameFormula, CoverCNFOARS.strengthenFrame,
            hl, Finset.mem_insert, hcl_mod]
          constructor
          · rintro ⟨⟨hF, hold⟩, hnew⟩
            refine ⟨hF, fun c hc ↦ ?_⟩
            rcases hc with rfl | hc
            · exact hnew
            · exact hold c hc
          · rintro ⟨hF, hall⟩
            exact ⟨⟨hF, fun c hc ↦ hall c (Or.inr hc)⟩, hall b (Or.inl rfl)⟩
        · have hl' : ¬(1 ≤ l.succ.val ∧ l.succ.val ≤ i.val + 1) := by
            rwa [hcond]
          simp only [hl', ↓reduceIte, BoundedLIAFormula.mem_sem_iff, hm_sem,
            CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula, models_coverFrameFormula,
            CoverCNFOARS.strengthenFrame, hl]
    hzero := by simp [R.hzero]
    hobs := R.hobs
    hrun := R.hrun.tail hstep
    hUstar := fun l c hc ↦ by
      simp only [CoverCNFOARS.strengthenFrame] at hc
      split_ifs at hc
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hb_U
        · exact R.hUstar l c hc
      · exact R.hUstar l c hc }, rfl, rfl⟩

/-- Simulate `addObligation` (`PDRStep.addObligation`) using `(G1)` (`GEQ_m`). -/
noncomputable def addObligation (R : CoverRun N initPred fearedPred Ustar k)
    {target : LIAFormula P} (htarget : target = fearedPred ∨ target ∈ R.obs)
    {m m' : Marking P} {t : T} (hfires : N.Fires m t m') (htgt : target.models m')
    (hmono_tgt : IsMonotonic target) :
    { R' : CoverRun N initPred fearedPred Ustar k //
      R'.oars = R.oars ∧ R'.frames = R.frames ∧
      (geqFormula m).toLIA ∈ R'.obs ∧ R'.obs = (geqFormula m).toLIA :: R.obs } := by
  have hgen := isGeneralization_G1 (N.firesSeq_single hfires) htgt hmono_tgt
  have hstep := PDRStep.addObligation (initPred := initPred)
    (frames := R.frames) (obs := R.obs) htarget hgen
  refine ⟨{
    oars := R.oars
    frames := R.frames
    obs := (geqFormula m).toLIA :: R.obs
    hsem := R.hsem
    hzero := R.hzero
    hobs := fun s hs ↦ by
      rcases List.mem_cons.mp hs with rfl | hs
      · have hr_tgt : ReachesFeared N fearedPred target := by
          rcases htarget with rfl | hmem
          · exact reachesFeared_self N target
          · exact R.hobs _ hmem
        exact reachesFeared_of_isGeneralization hr_tgt hgen
      · exact R.hobs s hs
    hrun := R.hrun.tail hstep
    hUstar := R.hUstar }, rfl, rfl, List.mem_cons_self, rfl⟩

/-- Simulate frame extension (`PDRStep.extend`) appending `F_{k+2} = ¬𝔽`. -/
noncomputable def extend (R : CoverRun N initPred fearedPred Ustar k)
    (hstrong : ∀ m m', (R.oars.posFormula (Fin.last k)).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m') :
    { R' : CoverRun N initPred fearedPred Ustar (k + 1) //
      R'.oars = R.oars.extendFrame hstrong } := by
  have hstep_strong :
      (((R.frames (Fin.last (k + 1))).onLeft.and (transFormula N).toLIA).and
        fearedPred.onRight).Unsat := by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA,
      models_transFormula] at h
    have hm := (BoundedLIAFormula.mem_sem_iff (R.frames (Fin.last (k + 1))) m).mpr h.1.1
    rw [R.hsem (Fin.last (k + 1)), BoundedLIAFormula.mem_sem_iff] at hm
    have hfl : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := rfl
    rw [hfl, CoverCNFOARS.frameFormula_succ] at hm
    exact hstrong m m' hm h.1.2 h.2
  have hstep := PDRStep.extend (initPred := initPred) (obs := R.obs) hstep_strong
  refine ⟨{
    oars := R.oars.extendFrame hstrong
    frames := Fin.snoc R.frames fearedPred.not
    obs := R.obs
    hsem := fun j ↦ by
      refine Fin.lastCases ?_ (fun l ↦ ?_) j
      · rw [Fin.snoc_last]
        have hfl : (Fin.last (k + 2) : Fin (k + 3)) = (Fin.last (k + 1)).succ := rfl
        rw [hfl, CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula]
        ext m
        simp [BoundedLIAFormula.mem_sem_iff, CoverCNFOARS.extendFrame, models_coverFrameFormula]
      · rw [Fin.snoc_castSucc (α := fun _ ↦ LIAFormula P), R.hsem l]
        refine Fin.cases rfl (fun l' ↦ ?_) l
        have hsc : l'.succ.castSucc = l'.castSucc.succ := rfl
        rw [CoverCNFOARS.frameFormula_succ, hsc, CoverCNFOARS.frameFormula_succ,
          CoverCNFOARS.posFormula, CoverCNFOARS.posFormula]
        simp only [CoverCNFOARS.extendFrame, Fin.snoc_castSucc]
    hzero := by
      have hz : (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc := rfl
      rw [hz, Fin.snoc_castSucc (α := fun _ ↦ LIAFormula P)]
      exact R.hzero
    hobs := R.hobs
    hrun := R.hrun.tail hstep
    hUstar := fun j ↦ Fin.lastCases
      (fun c hc' ↦ by simp [CoverCNFOARS.extendFrame] at hc')
      (fun l c hc' ↦ by
        simp only [CoverCNFOARS.extendFrame, Fin.snoc_castSucc] at hc'
        exact R.hUstar l c hc')
      j }, rfl⟩

private noncomputable def propagateList
    (i : Fin k) (frames : Fin (k + 2) → LIAFormula P) (obs : List (LIAFormula P))
    (hrun : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start
      (.running (k + 1) frames obs))
    (C : CoverCNFOARS N initPred fearedPred k)
    (hsem : ∀ j : Fin (k + 2), (frames j).sem = (C.frameFormula j).sem) :
    (bs : List (Marking P)) →
    (∀ b ∈ bs, b ∈ C.clauses i.castSucc ∧
      ∀ m m', (C.posFormula i.castSucc).models m →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m')) →
    { frames' : Fin (k + 2) → LIAFormula P //
      Relation.ReflTransGen (PDRStep N initPred fearedPred) .start
        (.running (k + 1) frames' obs) ∧
      frames' 0 = frames 0 ∧
      ∀ j : Fin (k + 2), (frames' j).sem =
        if j = i.succ.succ then
          (C.frameFormula j).sem ∩ { m | ∀ b ∈ bs, ¬(b ≤ m) }
        else (C.frameFormula j).sem }
  | [], _ => ⟨frames, hrun, rfl, fun j ↦ by
      split_ifs <;> simp [hsem j]⟩
  | b :: bs, hbs =>
    have hb := hbs b List.mem_cons_self
    let cl : LIAFormula P := (geqFormula b).not.toLIA
    have hcl_mod : ∀ m, cl.models m ↔ ¬(b ≤ m) := fun m ↦ by simp [cl, models_geqFormula]
    let recRest := propagateList i frames obs hrun C hsem bs
      (fun c hc ↦ hbs c (List.mem_cons_of_mem b hc))
    let frames' := recRest.1
    have hmem_unsat' : ((frames' i.succ.castSucc).and cl.not).Unsat := by
      have hne : i.succ.castSucc ≠ i.succ.succ := Fin.ne_of_lt i.succ.castSucc_lt_succ
      rw [BoundedLIAFormula.unsat_iff]
      intro m h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        Classical.not_not, hcl_mod] at h
      have hm := (BoundedLIAFormula.mem_sem_iff (frames' i.succ.castSucc) m).mpr h.1
      rw [recRest.2.2.2 i.succ.castSucc] at hm
      simp only [hne, ↓reduceIte, BoundedLIAFormula.mem_sem_iff] at hm
      have hcs : i.succ.castSucc = i.castSucc.succ := rfl
      rw [hcs, CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula,
        models_coverFrameFormula] at hm
      exact hm.2 b hb.1 h.2
    have hconsec_unsat' :
        (((frames' i.succ.castSucc).onLeft.and (transFormula N).toLIA).and
          cl.onRight.not).Unsat := by
      have hne : i.succ.castSucc ≠ i.succ.succ := Fin.ne_of_lt i.succ.castSucc_lt_succ
      rw [BoundedLIAFormula.unsat_pair_iff]
      intro m m' h
      simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
        BoundedLIAFormula.models_toLIA, models_transFormula, hcl_mod, Classical.not_not] at h
      have hm := (BoundedLIAFormula.mem_sem_iff (frames' i.succ.castSucc) m).mpr h.1.1
      rw [recRest.2.2.2 i.succ.castSucc] at hm
      simp only [hne, ↓reduceIte, BoundedLIAFormula.mem_sem_iff] at hm
      have hcs : i.succ.castSucc = i.castSucc.succ := rfl
      rw [hcs, CoverCNFOARS.frameFormula_succ] at hm
      exact hb.2 m m' hm h.1.2 h.2
    have hstep' := PDRStep.propagate (obs := obs) i.succ cl hmem_unsat' hconsec_unsat'
    ⟨fun j ↦ if j = i.succ.succ then (frames' j).and cl else frames' j,
      recRest.2.1.tail hstep',
      by
        have hne0 : (0 : Fin (k + 2)) ≠ i.succ.succ := (Fin.succ_ne_zero i.succ).symm
        simpa [hne0] using recRest.2.2.1,
      fun j ↦ by
        by_cases hj : j = i.succ.succ
        · subst hj
          ext m
          simp only [↓reduceIte, BoundedLIAFormula.mem_sem_iff, BoundedLIAFormula.models_and,
            hcl_mod, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
          have hm_rest := Set.ext_iff.mp (recRest.2.2.2 i.succ.succ) m
          simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
            BoundedLIAFormula.mem_sem_iff] at hm_rest
          rw [hm_rest]
          tauto
        · simp only [hj, ↓reduceIte]
          rw [recRest.2.2.2 j]
          simp only [hj, ↓reduceIte]⟩

/-- Simulate clause propagation at level `i` via a sequence of `PDRStep.propagate` steps. -/
noncomputable def propagateStep (R : CoverRun N initPred fearedPred Ustar k) (i : Fin k) :
    { R' : CoverRun N initPred fearedPred Ustar k //
      R'.oars = R.oars.propagateStep i ∧ R'.obs = R.obs } := by
  classical
  let bs := ((R.oars.clauses i.castSucc).filter
    (fun b ↦ ∀ m m', (R.oars.posFormula i.castSucc).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m'))).toList
  have hbs : ∀ b ∈ bs, b ∈ R.oars.clauses i.castSucc ∧
      ∀ m m', (R.oars.posFormula i.castSucc).models m →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m') := by
    intro b hb
    exact Finset.mem_filter.mp (Finset.mem_toList.mp hb)
  let prop := propagateList i R.frames R.obs R.hrun R.oars R.hsem bs hbs
  refine ⟨{
    oars := R.oars.propagateStep i
    frames := prop.1
    obs := R.obs
    hsem := fun j ↦ by
      rw [prop.2.2.2 j]
      by_cases hj : j = i.succ.succ
      · subst hj
        ext m
        simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, BoundedLIAFormula.mem_sem_iff]
        rw [CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula, models_coverFrameFormula,
          CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula, models_coverFrameFormula]
        simp only [CoverCNFOARS.propagateStep, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hF, hold⟩, hnew⟩
          refine ⟨hF, fun b hb ↦ ?_⟩
          rcases hb with hb | ⟨hb1, hb2⟩
          · exact hold b hb
          · exact hnew b (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hb1, hb2⟩))
        · rintro ⟨hF, hall⟩
          refine ⟨⟨hF, fun b hb ↦ hall b (Or.inl hb)⟩, fun b hb ↦ ?_⟩
          have hf := Finset.mem_filter.mp (Finset.mem_toList.mp hb)
          exact hall b (Or.inr hf)
      · simp only [hj, ↓reduceIte]
        revert hj
        refine Fin.cases (fun _ ↦ rfl) (fun l hj ↦ ?_) j
        have hne : l ≠ i.succ := fun heq ↦ hj (congrArg Fin.succ heq)
        simp [CoverCNFOARS.frameFormula_succ, CoverCNFOARS.posFormula,
          CoverCNFOARS.propagateStep, hne]
    hzero := prop.2.2.1.trans R.hzero
    hobs := R.hobs
    hrun := prop.2.1
    hUstar := fun l b hb ↦ by
      simp only [CoverCNFOARS.propagateStep] at hb
      split_ifs at hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact R.hUstar l b hb
        · exact R.hUstar i.castSucc b (Finset.mem_filter.mp hb).1
      · exact R.hUstar l b hb }, rfl, rfl⟩

private noncomputable def propagateAux (R : CoverRun N initPred fearedPred Ustar k) :
    (n : ℕ) → (hn : n ≤ k) →
    { R' : CoverRun N initPred fearedPred Ustar k //
      R'.oars = CoverCNFOARS.propagateClausesAux n hn R.oars ∧ R'.obs = R.obs }
  | 0, _ => ⟨R, rfl, rfl⟩
  | n + 1, hn =>
    let res1 := propagateAux R n (Nat.le_of_succ_le hn)
    let res2 := res1.1.propagateStep ⟨n, hn⟩
    ⟨res2.1, by simp [CoverCNFOARS.propagateClausesAux, res2.2.1, res1.2.1],
      res2.2.2.trans res1.2.2⟩

/-- Simulate full `propagateClauses` over `k` levels in `CoverRun`. -/
noncomputable def propagateClauses (R : CoverRun N initPred fearedPred Ustar k) :
    { R' : CoverRun N initPred fearedPred Ustar k //
      R'.oars = R.oars.propagateClauses ∧ R'.obs = R.obs } :=
  propagateAux R k le_rfl

theorem refuted_of_initStep (R : CoverRun N initPred fearedPred Ustar k) {b : Marking P}
    (hb_obs : (geqFormula b).toLIA ∈ R.obs)
    {m₀ m₁ : Marking P} (hm₀ : initPred.models m₀)
    (htr : m₀ = m₁ ∨ N.toLTS.UnlabelledTr m₀ m₁) (hb_le : b ≤ m₁) :
    Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted := by
  have hsat : (((R.frames 0).onLeft.and (transFormula N).toLIA).and
      (geqFormula b).toLIA.onRight).Sat := by
    rw [BoundedLIAFormula.sat_pair_iff]
    refine ⟨m₀, m₁, ?_⟩
    simp only [R.hzero, BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA,
      models_transFormula, models_geqFormula]
    exact ⟨⟨hm₀, htr⟩, hb_le⟩
  exact R.hrun.tail (PDRStep.concludeRefuted hb_obs hsat)

end CoverRun

end CoverabilityOARS

end Papers.arxiv_2208_03043
