module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.ManyToOne
public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2207_02057.Defs
public import Papers.arxiv_2207_02057.Dominance
public import Papers.arxiv_2207_02057.MaxWeight
public import Papers.arxiv_2207_02057.OptTwoStage
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Data.Fin.Basic

/-!
# Section 4.1: University-Admission Extension

Formalizes Section 4.1 (`main.tex:443-471`) of E. Bampis, B. Escoffier, and P. Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`): the 2-stage capacitated university-admission
(many-to-one) stable matching problem, bridged directly to
`Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance` and `ManyToOneMatching`.

Each university `u : Fin m` has integer capacity `cap u : ℕ` (generalizing positive integer
capacities `c_i`), students `Fin n` arrive between stage 1 (`W₁ ⊆ Fin n`) and stage 2 (`Fin n`),
and the objective is to minimize the number of stage-1 students whose assigned university changes
(or becomes unmatched) between stages 1 and 2 — not counting seat relabelings within the same
university (`main.tex:452-454`).

## Main definitions

* `TwoStageUnivAdmissionInstance`: 2-stage capacitated university-admission instance with complete
  strict preferences and stage-1 student subset `W₁`, exposing `stage1ManyToOne` and
  `stage2ManyToOne` as `ManyToOneInstance n m`.
* `univDivorces`, `univDivorceCount`, `univPreserved`: student-university assignment modifications
  and preserved assignments between stages 1 and 2 (`main.tex:452-454`).
* `StudentDominates`: student-side dominance between `ManyToOneMatching`s (dual to university
  dominance).
* `TwoStageUnivAdmissionInstance.cloneTwoStage`, `projectClone`, `liftClone`: seat-cloning
  reduction to `TwoStageArrivalInstance (∑ u, cap u) n` (`main.tex:446-450`).
* `opt2StageUnivWeight`, `opt2StageUnivStage1`, `opt2StageUnivStage2`: generalized `Opt-2-Stage`
  assigning weight `1` to every cloned pair `(u_j^ℓ, w_i)` when `A*₁(w_i) = u_j` (`main.tex:458`).

## Main results

* `isStage1Stable_projectClone`, `isStage2Stable_projectClone`, `isStage1Stable_liftClone`,
  `isStage2Stable_liftClone`: exact stability correspondence between cloned matchings and
  many-to-one assignments (`main.tex:450`).
* `univAdmission_dominance_cloned`, `univAdmission_dominance`: University-Admission Dominance
  Property (`main.tex:461-470`).
* `opt2StageUniv_isOptimal`: optimality of generalized `Opt-2-Stage` for 2-stage university
  admission (`main.tex:458`).
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching
open Cslib.Algorithms.Lean.MaxFlow

/-! ### 2-stage university-admission model (`ManyToOneInstance` / `ManyToOneMatching`) -/

/-- A 2-stage university-admission instance (`main.tex:445-452`) with `m` universities (`Fin m`)
having capacities `cap : Fin m → ℕ`, `n` stage-2 students (`Fin n`), stage-1 student subset
`W₁ ⊆ Fin n`, and complete strict preferences `prefs` (universities as `menPref`, students as
`womenPref`). -/
@[ext]
structure TwoStageUnivAdmissionInstance (m n : ℕ) where
  /-- Strict complete preferences (`menPref u` = university `u`'s ranking of students,
  `womenPref w` = student `w`'s ranking of universities). -/
  prefs : CompleteInstance m n
  /-- Capacity `c_i` of each university `u : Fin m`. -/
  cap : Fin m → ℕ
  /-- Subset `W₁ ⊆ W₂` of students present at stage 1. -/
  W₁ : Finset (Fin n)

namespace TwoStageUnivAdmissionInstance

variable {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)

/-- Total seat capacity `∑ u, cap u`. -/
abbrev totalCap : ℕ := ∑ u : Fin m, I.cap u

/-- Stage-1 many-to-one Hospitals–Residents market on students `W₁` and universities `Fin m`. -/
@[expose] def stage1ManyToOne : ManyToOneInstance n m where
  resPref w := if w ∈ I.W₁ then List.ofFn (I.prefs.womenPref w) else []
  hospPref u := (List.ofFn (I.prefs.menPref u)).filter (· ∈ I.W₁)
  quota := I.cap

/-- Stage-2 many-to-one Hospitals–Residents market on all students `Fin n` and universities
`Fin m`. -/
@[expose] def stage2ManyToOne : ManyToOneInstance n m where
  resPref w := List.ofFn (I.prefs.womenPref w)
  hospPref u := List.ofFn (I.prefs.menPref u)
  quota := I.cap

/-- `A₁` is a stable university-admission assignment at stage 1. -/
@[expose] def IsStage1Stable (A₁ : ManyToOneMatching n m) : Prop :=
  I.stage1ManyToOne.IsStable A₁

/-- `A₂` is a stable university-admission assignment at stage 2. -/
@[expose] def IsStage2Stable (A₂ : ManyToOneMatching n m) : Prop :=
  I.stage2ManyToOne.IsStable A₂

theorem stage1ManyToOne_resRank_some {w : Fin n} (hw : w ∈ I.W₁) (u : Fin m) :
    I.stage1ManyToOne.resRank w (some u) = (I.prefs.womenRank w u).val := by
  simp only [ManyToOneInstance.resRank_some, stage1ManyToOne, hw, ↓reduceIte]
  exact I.prefs.toIncomplete_recvRank_some w u

theorem stage1ManyToOne_resRank_none {w : Fin n} (hw : w ∈ I.W₁) :
    I.stage1ManyToOne.resRank w none = m := by
  simp [ManyToOneInstance.resRank_none, stage1ManyToOne, hw]

theorem stage2ManyToOne_resRank_some (w : Fin n) (u : Fin m) :
    I.stage2ManyToOne.resRank w (some u) = (I.prefs.womenRank w u).val :=
  I.prefs.toIncomplete_recvRank_some w u

theorem stage2ManyToOne_resRank_none (w : Fin n) :
    I.stage2ManyToOne.resRank w none = m :=
  List.length_ofFn

theorem stage2ManyToOne_hospRank (u : Fin m) (w : Fin n) :
    I.stage2ManyToOne.hospRank u w = (I.prefs.menRank u w).val :=
  I.prefs.toIncomplete_propRank_some u w

theorem stage1ManyToOne_hospRank_lt_iff (u : Fin m) {w₁ w₂ : Fin n}
    (hw₁ : w₁ ∈ I.W₁) (hw₂ : w₂ ∈ I.W₁) :
    I.stage1ManyToOne.hospRank u w₁ < I.stage1ManyToOne.hospRank u w₂ ↔
      I.prefs.menRank u w₁ < I.prefs.menRank u w₂ := by
  simpa [ManyToOneInstance.hospRank, stage1ManyToOne, IncompleteInstance.propRank_some,
    I.prefs.restrict_propPref_of_mem (Finset.mem_univ u)] using
    I.prefs.restrict_propRank_lt_iff (U := Finset.univ) (W := I.W₁) (Finset.mem_univ u) hw₁ hw₂

theorem mem_stage1ManyToOne_hospPref_iff (u : Fin m) (w : Fin n) :
    w ∈ I.stage1ManyToOne.hospPref u ↔ w ∈ I.W₁ := by
  simp only [stage1ManyToOne, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact I.prefs.mem_toIncomplete_propPref u w

theorem mem_stage1ManyToOne_resPref_iff (w : Fin n) (u : Fin m) :
    u ∈ I.stage1ManyToOne.resPref w ↔ w ∈ I.W₁ := by
  by_cases hw : w ∈ I.W₁
  · simp only [stage1ManyToOne, hw, ↓reduceIte, iff_true]
    exact I.prefs.mem_toIncomplete_recvPref w u
  · simp [stage1ManyToOne, hw]

end TwoStageUnivAdmissionInstance

/-! ### Assignment modification count and student-dominance -/

/-- Set of students whose assigned university changed (or became unmatched) between `A₁` and `A₂`
(`main.tex:452-454`). -/
@[expose] def univDivorces {n m : ℕ} (A₁ A₂ : ManyToOneMatching n m) : Finset (Fin n) :=
  Finset.univ.filter fun w => (A₁.hospital w).isSome ∧ A₁.hospital w ≠ A₂.hospital w

/-- Number of modified student-university assignments between `A₁` and `A₂` (`main.tex:452`). -/
@[expose] def univDivorceCount {n m : ℕ} (A₁ A₂ : ManyToOneMatching n m) : ℕ :=
  (univDivorces A₁ A₂).card

/-- Set of students assigned to the exact same university in both `A₁` and `A₂`. -/
@[expose] def univPreserved {n m : ℕ} (A₁ A₂ : ManyToOneMatching n m) : Finset (Fin n) :=
  Finset.univ.filter fun w => (A₁.hospital w).isSome ∧ A₁.hospital w = A₂.hospital w

theorem mem_univDivorces {n m : ℕ} {A₁ A₂ : ManyToOneMatching n m} {w : Fin n} :
    w ∈ univDivorces A₁ A₂ ↔ (A₁.hospital w).isSome ∧ A₁.hospital w ≠ A₂.hospital w := by
  simp [univDivorces]

theorem mem_univPreserved {n m : ℕ} {A₁ A₂ : ManyToOneMatching n m} {w : Fin n} :
    w ∈ univPreserved A₁ A₂ ↔ (A₁.hospital w).isSome ∧ A₁.hospital w = A₂.hospital w := by
  simp [univPreserved]

/-- `univDivorceCount A₁ A₂ + (univPreserved A₁ A₂).card = A₁.matchedResidents.card`. -/
theorem univDivorceCount_add_card_preserved {n m : ℕ} (A₁ A₂ : ManyToOneMatching n m) :
    univDivorceCount A₁ A₂ + (univPreserved A₁ A₂).card = A₁.matchedResidents.card := by
  have hdisj : Disjoint (univDivorces A₁ A₂) (univPreserved A₁ A₂) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (mem_univDivorces.1 h1).2 (mem_univPreserved.1 h2).2
  have hunion : univDivorces A₁ A₂ ∪ univPreserved A₁ A₂ = A₁.matchedResidents := by
    ext w
    simp only [Finset.mem_union, mem_univDivorces, mem_univPreserved,
      ManyToOneMatching.mem_matchedResidents]
    by_cases hEq : A₁.hospital w = A₂.hospital w <;> simp [hEq]
  rw [univDivorceCount, ← Finset.card_union_of_disjoint hdisj, hunion]

theorem univDivorceCount_le_iff_card_preserved_ge {n m : ℕ}
    {A₁ A₂ A₂' : ManyToOneMatching n m} :
    univDivorceCount A₁ A₂ ≤ univDivorceCount A₁ A₂' ↔
      (univPreserved A₁ A₂').card ≤ (univPreserved A₁ A₂).card := by
  have h1 := univDivorceCount_add_card_preserved A₁ A₂
  have h2 := univDivorceCount_add_card_preserved A₁ A₂'
  omega

/-- Student-side dominance on a `ManyToOneInstance`: every student weakly prefers `A₁` to `A'₁`
(by opposing interests, dual to `A'₁` university-dominating `A₁`). -/
@[expose] def StudentDominates {n m : ℕ} (M : ManyToOneInstance n m)
    (A₁ A'₁ : ManyToOneMatching n m) : Prop :=
  ∀ w : Fin n, M.resRank w (A₁.hospital w) ≤ M.resRank w (A'₁.hospital w)

/-! ### Seat-cloning reduction (`main.tex:446-450`) -/

/-- Cloned seat index `u_i^j` in `Fin (∑ u, cap u)`. -/
@[expose] def seat {m : ℕ} (cap : Fin m → ℕ) (u : Fin m) (j : Fin (cap u)) :
    Fin (∑ u : Fin m, cap u) :=
  finSigmaFinEquiv ⟨u, j⟩

/-- Underlying university `u` of a cloned seat `s`. -/
@[expose] def seatUniv {m : ℕ} (cap : Fin m → ℕ) (s : Fin (∑ u : Fin m, cap u)) : Fin m :=
  (finSigmaFinEquiv (n := cap).symm s).1

/-- Within-university seat index `j : Fin (cap (seatUniv cap s))` of a cloned seat `s`. -/
@[expose] def seatIdx {m : ℕ} (cap : Fin m → ℕ) (s : Fin (∑ u : Fin m, cap u)) :
    Fin (cap (seatUniv cap s)) :=
  (finSigmaFinEquiv (n := cap).symm s).2

theorem seatUniv_seat {m : ℕ} (cap : Fin m → ℕ) (u : Fin m) (j : Fin (cap u)) :
    seatUniv cap (seat cap u j) = u := by
  simp [seatUniv, seat]

theorem seatIdx_seat_val {m : ℕ} (cap : Fin m → ℕ) (u : Fin m) (j : Fin (cap u)) :
    (seatIdx cap (seat cap u j)).val = j.val := by
  have h : finSigmaFinEquiv (n := cap).symm (seat cap u j) = ⟨u, j⟩ :=
    finSigmaFinEquiv.symm_apply_apply ⟨u, j⟩
  exact congrArg (fun x : (v : Fin m) × Fin (cap v) => x.2.val) h

theorem seat_eta {m : ℕ} (cap : Fin m → ℕ) (s : Fin (∑ u : Fin m, cap u)) :
    seat cap (seatUniv cap s) (seatIdx cap s) = s := by
  simp [seat, seatUniv, seatIdx]

theorem seat_injective {m : ℕ} (cap : Fin m → ℕ) {u₁ u₂ : Fin m}
    {j₁ : Fin (cap u₁)} {j₂ : Fin (cap u₂)}
    (h : seat cap u₁ j₁ = seat cap u₂ j₂) :
    u₁ = u₂ ∧ j₁.val = j₂.val := by
  have hsig : (⟨u₁, j₁⟩ : (u : Fin m) × Fin (cap u)) = ⟨u₂, j₂⟩ :=
    finSigmaFinEquiv.injective h
  cases hsig
  exact ⟨rfl, rfl⟩

/-- Expand a student's preference permutation `σ` over universities `Fin m` into a permutation over
all cloned seats `Fin (∑ u, cap u)` by replacing each university `u` with its contiguous block of
seats `u^0, u^1, …, u^{cap u - 1}` (`main.tex:448`). -/
def expandPref {m : ℕ} (cap : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (∑ u : Fin m, cap u)) :=
  let hsum : (∑ k : Fin m, cap (σ k)) = ∑ u : Fin m, cap u := Equiv.sum_comp σ cap
  let eSigma : ((k : Fin m) × Fin (cap (σ k))) ≃ ((u : Fin m) × Fin (cap u)) :=
    { toFun := fun ⟨k, j⟩ => ⟨σ k, j⟩
      invFun := fun ⟨u, j⟩ => ⟨σ.symm u, Fin.cast (by simp) j⟩
      left_inv := fun ⟨k, j⟩ =>
        Sigma.ext (σ.symm_apply_apply k) ((Fin.heq_ext_iff (by simp)).2 rfl)
      right_inv := fun ⟨u, j⟩ =>
        Sigma.ext (σ.apply_symm_apply u) ((Fin.heq_ext_iff (by simp)).2 rfl) }
  (finCongr hsum.symm).trans <|
    (finSigmaFinEquiv (n := fun k => cap (σ k))).symm.trans <|
      eSigma.trans (finSigmaFinEquiv (n := cap))

/-- Exact lexicographic rank comparison in `expandPref`: seat `s₁` is preferred to seat `s₂` iff
`seatUniv s₁` is strictly preferred to `seatUniv s₂`, or they belong to the same university and
`(seatIdx s₁).val < (seatIdx s₂).val` (`main.tex:448`). -/
theorem expandPref_symm_lt_iff {m : ℕ} (cap : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
    (s₁ s₂ : Fin (∑ u : Fin m, cap u)) :
    (expandPref cap σ).symm s₁ < (expandPref cap σ).symm s₂ ↔
      σ.symm (seatUniv cap s₁) < σ.symm (seatUniv cap s₂) ∨
        (seatUniv cap s₁ = seatUniv cap s₂ ∧ (seatIdx cap s₁).val < (seatIdx cap s₂).val) := by
  have hsym : ∀ s : Fin (∑ u : Fin m, cap u),
      ((expandPref cap σ).symm s).val =
        (finSigmaFinEquiv (n := fun k => cap (σ k))
          ⟨σ.symm (seatUniv cap s), Fin.cast (by simp) (seatIdx cap s)⟩).val := fun s => by
    simp [expandPref, seatUniv, seatIdx]
    rfl
  rw [Fin.lt_def, hsym s₁, hsym s₂, ← Fin.lt_def,
    TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff]
  simp only [Fin.val_cast, σ.symm.injective.eq_iff]

/-- Seat-cloned one-to-one `TwoStageArrivalInstance` associated to a university-admission instance
(`main.tex:446-449`). -/
def TwoStageUnivAdmissionInstance.cloneTwoStage {m n : ℕ}
    (I : TwoStageUnivAdmissionInstance m n) : TwoStageArrivalInstance I.totalCap n where
  prefs :=
    { menPref := fun s => I.prefs.menPref (seatUniv I.cap s)
      womenPref := fun w => expandPref I.cap (I.prefs.womenPref w) }
  W₁ := I.W₁

theorem cloneTwoStage_menRank {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (s : Fin I.totalCap) (w : Fin n) :
    I.cloneTwoStage.prefs.menRank s w = I.prefs.menRank (seatUniv I.cap s) w := by
  rw [CompleteInstance.menRank_eq_iff]
  exact I.prefs.menPref_menRank (seatUniv I.cap s) w

theorem cloneTwoStage_womenRank_lt_iff {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (w : Fin n) (s₁ s₂ : Fin I.totalCap) :
    I.cloneTwoStage.prefs.womenRank w s₁ < I.cloneTwoStage.prefs.womenRank w s₂ ↔
      I.prefs.womenRank w (seatUniv I.cap s₁) < I.prefs.womenRank w (seatUniv I.cap s₂) ∨
        (seatUniv I.cap s₁ = seatUniv I.cap s₂ ∧
          (seatIdx I.cap s₁).val < (seatIdx I.cap s₂).val) :=
  expandPref_symm_lt_iff I.cap (I.prefs.womenPref w) s₁ s₂

/-! ### Projection and stability preservation -/

/-- Project a one-to-one matching on cloned seats back to a `ManyToOneMatching` by mapping each
matched seat `s` to its university `seatUniv cap s`. -/
@[expose] def projectClone {m n : ℕ} (cap : Fin m → ℕ)
    (M : PartialMatching (∑ u : Fin m, cap u) n) : ManyToOneMatching n m where
  hospital w := (M.symm w).map (seatUniv cap)

theorem projectClone_hospital {m n : ℕ} (cap : Fin m → ℕ)
    (M : PartialMatching (∑ u : Fin m, cap u) n) (w : Fin n) :
    (projectClone cap M).hospital w = (M.symm w).map (seatUniv cap) := rfl

private theorem card_some_seats {m : ℕ} (cap : Fin m → ℕ) (u : Fin m) :
    (Finset.univ.image (fun j : Fin (cap u) => some (seat cap u j))).card = cap u := by
  rw [Finset.card_image_of_injective _ fun j₁ j₂ h =>
      Fin.ext (seat_injective cap (Option.some.inj h)).2,
    Finset.card_univ, Fintype.card_fin]

theorem projectClone_isFeasible {m n : ℕ} (cap : Fin m → ℕ)
    (M : PartialMatching (∑ u : Fin m, cap u) n) (u : Fin m) :
    ((projectClone cap M).residents u).card ≤ cap u := by
  rw [← card_some_seats cap u]
  refine Finset.card_le_card_of_injOn (fun w => M.symm w) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, ManyToOneMatching.mem_residents, projectClone_hospital,
      Option.map_eq_some_iff] at hw
    obtain ⟨s, hs, hsu⟩ := hw
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨Fin.cast (by rw [hsu]) (seatIdx cap s), Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hs]
    congr 1
    have hsig : (⟨u, Fin.cast (by rw [hsu]) (seatIdx cap s)⟩ : (v : Fin m) × Fin (cap v)) =
        ⟨seatUniv cap s, seatIdx cap s⟩ :=
      Sigma.ext hsu.symm ((Fin.heq_ext_iff (congrArg cap hsu.symm)).2 rfl)
    exact (congrArg finSigmaFinEquiv hsig).trans (seat_eta cap s)
  · intro w₁ hw₁ w₂ hw₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, ManyToOneMatching.mem_residents, projectClone_hospital,
      Option.map_eq_some_iff] at hw₁
    obtain ⟨s, hs, _⟩ := hw₁
    exact Option.some.inj ((M.eq_some_iff.1 hs).symm.trans (M.eq_some_iff.1 (hEq ▸ hs)))

private theorem exists_unmatched_seat_of_card_lt {m n : ℕ} (cap : Fin m → ℕ)
    (M : PartialMatching (∑ u : Fin m, cap u) n) (u : Fin m)
    (hlt : ((projectClone cap M).residents u).card < cap u) :
    ∃ j : Fin (cap u), M (seat cap u j) = none := by
  by_contra h
  push Not at h
  have hle : cap u ≤ ((projectClone cap M).residents u).card := by
    have hcard_univ : (Finset.univ : Finset (Fin (cap u))).card = cap u := by simp
    rw [← hcard_univ]
    refine Finset.card_le_card_of_injOn
      (fun j : Fin (cap u) => (M (seat cap u j)).get (Option.isSome_iff_ne_none.2 (h j)))
      ?_ ?_
    · intro j _
      rw [Finset.mem_coe, ManyToOneMatching.mem_residents, projectClone_hospital]
      have hM : M (seat cap u j) =
          some ((M (seat cap u j)).get (Option.isSome_iff_ne_none.2 (h j))) :=
        (Option.some_get _).symm
      rw [M.eq_some_iff.2 hM, Option.map_some, seatUniv_seat]
    · intro j₁ _ j₂ _ hEq
      dsimp only at hEq
      have h1 : M (seat cap u j₁) =
          some ((M (seat cap u j₁)).get (Option.isSome_iff_ne_none.2 (h j₁))) :=
        (Option.some_get _).symm
      have h2 : M (seat cap u j₂) =
          some ((M (seat cap u j₂)).get (Option.isSome_iff_ne_none.2 (h j₂))) :=
        (Option.some_get _).symm
      have hseat : seat cap u j₁ = seat cap u j₂ := M.inj h1 (hEq ▸ h2)
      exact Fin.ext (seat_injective cap hseat).2
  omega

/-- Any stage-1 stable matching of the cloned instance projects to a stage-1 stable
`ManyToOneMatching` (`main.tex:450`). -/
theorem isStage1Stable_projectClone {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {M : PartialMatching I.totalCap n} (hM : I.cloneTwoStage.IsStage1Stable M) :
    I.IsStage1Stable (projectClone I.cap M) := by
  have ⟨hdom, hnb⟩ := (I.cloneTwoStage.prefs.isStable_restrict_iff M).1 hM
  refine ⟨projectClone_isFeasible I.cap M, ?_, ?_⟩
  · intro w u hwu
    rw [projectClone_hospital, Option.map_eq_some_iff] at hwu
    obtain ⟨s, hs, _⟩ := hwu
    have hwW₁ : w ∈ I.W₁ := (hdom s w (M.eq_some_iff.1 hs)).2
    exact ⟨(I.mem_stage1ManyToOne_resPref_iff w u).2 hwW₁,
      (I.mem_stage1ManyToOne_hospPref_iff u w).2 hwW₁⟩
  · intro w u ⟨hw_lt, hw_acc, hside⟩
    have hwW₁ : w ∈ I.W₁ := (I.mem_stage1ManyToOne_hospPref_iff u w).1 hw_acc
    have hwu_lt : ∀ j : Fin (I.cap u),
        M.symm w = none ∨ ∃ s', M.symm w = some s' ∧
          I.cloneTwoStage.prefs.womenRank w (seat I.cap u j) <
            I.cloneTwoStage.prefs.womenRank w s' := by
      intro j
      cases hMw : M.symm w with
      | none => exact Or.inl rfl
      | some s' =>
        refine Or.inr ⟨s', rfl, ?_⟩
        rw [projectClone_hospital, hMw, Option.map_some,
          I.stage1ManyToOne_resRank_some hwW₁, I.stage1ManyToOne_resRank_some hwW₁] at hw_lt
        rw [cloneTwoStage_womenRank_lt_iff]
        exact Or.inl (by rwa [seatUniv_seat])
    rcases hside with hcap | ⟨w', hw', hlt⟩
    · obtain ⟨j, hj⟩ := exists_unmatched_seat_of_card_lt I.cap M u hcap
      exact hnb (seat I.cap u j) (Finset.mem_univ _) w hwW₁ ⟨Or.inl hj, hwu_lt j⟩
    · rw [ManyToOneMatching.mem_residents, projectClone_hospital, Option.map_eq_some_iff] at hw'
      obtain ⟨s, hs, hsu⟩ := hw'
      have hw'W₁ : w' ∈ I.W₁ := (hdom s w' (M.eq_some_iff.1 hs)).2
      rw [I.stage1ManyToOne_hospRank_lt_iff u hwW₁ hw'W₁] at hlt
      have hM_s : M s = some w' := M.eq_some_iff.1 hs
      have hwu_s : M.symm w = none ∨ ∃ s', M.symm w = some s' ∧
          I.cloneTwoStage.prefs.womenRank w s < I.cloneTwoStage.prefs.womenRank w s' := by
        cases hMw : M.symm w with
        | none => exact Or.inl rfl
        | some s' =>
          refine Or.inr ⟨s', rfl, ?_⟩
          rw [projectClone_hospital, hMw, Option.map_some,
            I.stage1ManyToOne_resRank_some hwW₁, I.stage1ManyToOne_resRank_some hwW₁] at hw_lt
          rw [cloneTwoStage_womenRank_lt_iff]
          exact Or.inl (by rwa [hsu])
      exact hnb s (Finset.mem_univ _) w hwW₁
        ⟨Or.inr ⟨w', hM_s, by rw [cloneTwoStage_menRank, cloneTwoStage_menRank, hsu]; exact hlt⟩,
          hwu_s⟩

/-- Any stage-2 stable matching of the cloned instance projects to a stage-2 stable
`ManyToOneMatching` (`main.tex:450`). -/
theorem isStage2Stable_projectClone {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {M : PartialMatching I.totalCap n} (hM : I.cloneTwoStage.IsStage2Stable M) :
    I.IsStage2Stable (projectClone I.cap M) := by
  refine ⟨projectClone_isFeasible I.cap M, ?_, ?_⟩
  · intro w u _
    exact ⟨I.prefs.mem_toIncomplete_recvPref w u, I.prefs.mem_toIncomplete_propPref u w⟩
  · intro w u ⟨hw_lt, _, hside⟩
    have hwu_s : ∀ s : Fin I.totalCap, seatUniv I.cap s = u →
        M.symm w = none ∨ ∃ s', M.symm w = some s' ∧
          I.cloneTwoStage.prefs.womenRank w s < I.cloneTwoStage.prefs.womenRank w s' := by
      intro s hsu
      cases hMw : M.symm w with
      | none => exact Or.inl rfl
      | some s' =>
        refine Or.inr ⟨s', rfl, ?_⟩
        rw [projectClone_hospital, hMw, Option.map_some,
          I.stage2ManyToOne_resRank_some, I.stage2ManyToOne_resRank_some] at hw_lt
        rw [cloneTwoStage_womenRank_lt_iff]
        exact Or.inl (by rwa [hsu])
    have hne : ∀ s : Fin I.totalCap, seatUniv I.cap s = u → M s ≠ some w := by
      intro s hsu hEq
      have hMw : M.symm w = some s := M.eq_some_iff.2 hEq
      rw [projectClone_hospital, hMw, Option.map_some, hsu] at hw_lt
      exact lt_irrefl _ hw_lt
    rcases hside with hcap | ⟨w', hw', hlt⟩
    · obtain ⟨j, hj⟩ := exists_unmatched_seat_of_card_lt I.cap M u hcap
      exact hM (seat I.cap u j) w
        ⟨hne _ (seatUniv_seat I.cap u j), Or.inl hj, hwu_s _ (seatUniv_seat I.cap u j)⟩
    · rw [ManyToOneMatching.mem_residents, projectClone_hospital, Option.map_eq_some_iff] at hw'
      obtain ⟨s, hs, hsu⟩ := hw'
      rw [I.stage2ManyToOne_hospRank, I.stage2ManyToOne_hospRank] at hlt
      exact hM s w ⟨hne s hsu,
        Or.inr ⟨w', M.eq_some_iff.1 hs,
          by rw [cloneTwoStage_menRank, cloneTwoStage_menRank, hsu]; exact hlt⟩, hwu_s s hsu⟩

/-! ### Canonical seat-ordered lifting -/

/-- List of students admitted to university `u` under `A`, ordered strictly by `u`'s preference
ranking `I.prefs.menPref u`. -/
private def admittedList {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) : List (Fin n) :=
  (List.ofFn (I.prefs.menPref u)).filter fun w => decide (A.hospital w = some u)

private theorem mem_admittedList_iff {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) (w : Fin n) :
    w ∈ admittedList I A u ↔ A.hospital w = some u := by
  simp only [admittedList, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact I.prefs.mem_toIncomplete_propPref u w

private theorem nodup_admittedList {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) :
    (admittedList I A u).Nodup :=
  (I.prefs.nodup_toIncomplete_propPref u).filter _

private theorem toFinset_admittedList {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) :
    (admittedList I A u).toFinset = A.residents u := by
  ext w
  simp [mem_admittedList_iff]

private theorem length_admittedList {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) :
    (admittedList I A u).length = (A.residents u).card := by
  rw [← toFinset_admittedList I A u, List.toFinset_card_of_nodup (nodup_admittedList I A u)]

private theorem pairwise_admittedList {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) :
    (admittedList I A u).Pairwise fun w₁ w₂ => I.prefs.menRank u w₁ < I.prefs.menRank u w₂ := by
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn, I.prefs.menRank_menPref]
  exact hij

private theorem admittedList_rank_lt {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (u : Fin m) {i j : ℕ}
    (hj : j < (admittedList I A u).length) (hij : i < j) :
    I.prefs.menRank u ((admittedList I A u)[i]'(lt_trans hij hj)) <
      I.prefs.menRank u ((admittedList I A u)[j]'hj) :=
  (List.pairwise_iff_getElem.1 (pairwise_admittedList I A u)) i j (lt_trans hij hj) hj hij

/-- Canonically lift a feasible `ManyToOneMatching` `A` to a one-to-one matching on cloned seats
by assigning university `u`'s admitted students to seats `0, 1, …, (A.residents u).card - 1` in
`u`'s strict preference order. -/
def liftClone {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n) (A : ManyToOneMatching n m) :
    PartialMatching I.totalCap n :=
  PartialMatching.ofInjOn
    (fun s => (admittedList I A (seatUniv I.cap s))[(seatIdx I.cap s).val]?)
    (fun s₁ s₂ w h1 h2 => by
      have hw1 : w ∈ admittedList I A (seatUniv I.cap s₁) := List.mem_of_getElem? h1
      have hw2 : w ∈ admittedList I A (seatUniv I.cap s₂) := List.mem_of_getElem? h2
      have hu : seatUniv I.cap s₁ = seatUniv I.cap s₂ :=
        Option.some.inj (((mem_admittedList_iff I A _ w).1 hw1).symm.trans
          ((mem_admittedList_iff I A _ w).1 hw2))
      have h1' : (admittedList I A (seatUniv I.cap s₂))[(seatIdx I.cap s₁).val]? = some w := by
        simpa [hu] using h1
      obtain ⟨hl1, hg1⟩ := List.getElem?_eq_some_iff.1 h1'
      obtain ⟨hl2, hg2⟩ := List.getElem?_eq_some_iff.1 h2
      have hidx : (seatIdx I.cap s₁).val = (seatIdx I.cap s₂).val :=
        (List.Nodup.getElem_inj_iff (nodup_admittedList I A (seatUniv I.cap s₂))).1
          (hg1.trans hg2.symm)
      have hsig : finSigmaFinEquiv (n := I.cap).symm s₁ =
          finSigmaFinEquiv (n := I.cap).symm s₂ :=
        Sigma.ext hu ((Fin.heq_ext_iff (congrArg I.cap hu)).2 hidx)
      exact finSigmaFinEquiv.symm.injective hsig)

private theorem liftClone_apply {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (s : Fin I.totalCap) :
    liftClone I A s = (admittedList I A (seatUniv I.cap s))[(seatIdx I.cap s).val]? := rfl

theorem projectClone_liftClone {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A : ManyToOneMatching n m) (hfeas : ∀ u, (A.residents u).card ≤ I.cap u) :
    projectClone I.cap (liftClone I A) = A := by
  ext w
  rw [projectClone_hospital]
  cases hAw : A.hospital w with
  | none =>
    cases hsym : (liftClone I A).symm w with
    | none => rfl
    | some s =>
      have hw : w ∈ admittedList I A (seatUniv I.cap s) :=
        List.mem_of_getElem? ((liftClone I A).eq_some_iff.1 hsym)
      exact absurd (((mem_admittedList_iff I A _ w).1 hw).symm.trans hAw) (by simp)
  | some u =>
    have hw : w ∈ admittedList I A u := (mem_admittedList_iff I A u w).2 hAw
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.1 hw
    have hidx_cap : idx < I.cap u :=
      lt_of_lt_of_le (by rwa [length_admittedList] at hidx_lt) (hfeas u)
    let s : Fin I.totalCap := seat I.cap u ⟨idx, hidx_cap⟩
    have hMs : liftClone I A s = some w := by
      rw [liftClone_apply, seatIdx_seat_val, seatUniv_seat]
      exact List.getElem?_eq_some_iff.2 ⟨hidx_lt, hget⟩
    rw [(liftClone I A).eq_some_iff.2 hMs, Option.map_some, seatUniv_seat]

/-- Any stage-1 stable `ManyToOneMatching` lifts to a stage-1 stable matching of the cloned
instance (`main.tex:450`). -/
theorem isStage1Stable_liftClone {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {A : ManyToOneMatching n m} (hA : I.IsStage1Stable A) :
    I.cloneTwoStage.IsStage1Stable (liftClone I A) := by
  have hproj : projectClone I.cap (liftClone I A) = A := projectClone_liftClone I A hA.1
  refine (I.cloneTwoStage.prefs.isStable_restrict_iff (liftClone I A)).2 ⟨?_, ?_⟩
  · intro s w hsw
    have hwA : A.hospital w = some (seatUniv I.cap s) :=
      (mem_admittedList_iff I A _ w).1 (List.mem_of_getElem? hsw)
    exact ⟨Finset.mem_univ s, (I.mem_stage1ManyToOne_resPref_iff w _).1 (hA.2.1 w _ hwA).1⟩
  · intro s _ w hwW₁ ⟨hpu, hwu⟩
    let u := seatUniv I.cap s
    -- Rule out `A.hospital w = some u` using seat ordering within `u`.
    have hne_u : A.hospital w ≠ some u := by
      intro hAw
      have hsym : (liftClone I A).symm w ≠ none := by
        intro hnone
        have hEq := congrArg (fun M => M.hospital w) hproj
        simp [projectClone_hospital, hnone, hAw] at hEq
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hsym)
      have hs'u : seatUniv I.cap s' = u := by
        have hEq := congrArg (fun M => M.hospital w) hproj
        simpa [projectClone_hospital, hs', hAw] using hEq
      rw [hs'] at hwu
      rcases hwu with hnone | ⟨s'', hs'', hlt⟩
      · cases hnone
      · have hs''eq : s'' = s' := Option.some.inj hs''.symm
        rw [hs''eq, cloneTwoStage_womenRank_lt_iff] at hlt
        rcases hlt with hult | ⟨_, hidx_lt⟩
        · exact lt_irrefl _ (hs'u ▸ hult)
        · have hs'_get : (admittedList I A u)[(seatIdx I.cap s').val]? = some w := by
            have hget := (liftClone I A).eq_some_iff.1 hs'
            rw [liftClone_apply] at hget
            exact (congrArg (fun v => (admittedList I A v)[(seatIdx I.cap s').val]?)
              hs'u).symm.trans hget
          obtain ⟨hl', hg'⟩ := List.getElem?_eq_some_iff.1 hs'_get
          have hl : (seatIdx I.cap s).val < (admittedList I A u).length := lt_trans hidx_lt hl'
          have hMs : liftClone I A s = some ((admittedList I A u)[(seatIdx I.cap s).val]'hl) := by
            rw [liftClone_apply]
            exact List.getElem?_eq_some_iff.2 ⟨hl, rfl⟩
          rcases hpu with hnone | ⟨w', hw', hmlt⟩
          · simp [hMs] at hnone
          · have hw'eq : w' = (admittedList I A u)[(seatIdx I.cap s).val]'hl :=
              Option.some.inj (hw'.symm.trans hMs)
            rw [hw'eq, cloneTwoStage_menRank] at hmlt
            have hord := admittedList_rank_lt I A u hl' hidx_lt
            rw [hg'] at hord
            exact lt_asymm hord hmlt
    -- Hence `w` strictly prefers `u` to `A.hospital w`, contradicting `hA.2.2 w u`.
    refine hA.2.2 w u ⟨?_, (I.mem_stage1ManyToOne_hospPref_iff u w).2 hwW₁, ?_⟩
    · cases hAw : A.hospital w with
      | none =>
        rw [I.stage1ManyToOne_resRank_some hwW₁, I.stage1ManyToOne_resRank_none hwW₁]
        exact (I.prefs.womenRank w u).isLt
      | some u' =>
        have hu'ne : u' ≠ u := fun heq => hne_u (heq ▸ hAw)
        have hsym : (liftClone I A).symm w ≠ none := by
          intro hnone
          have hEq := congrArg (fun M => M.hospital w) hproj
          simp [projectClone_hospital, hnone, hAw] at hEq
        obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hsym)
        have hs'u' : seatUniv I.cap s' = u' := by
          have hEq := congrArg (fun M => M.hospital w) hproj
          simpa [projectClone_hospital, hs', hAw] using hEq
        rw [hs'] at hwu
        rcases hwu with hnone | ⟨s'', hs'', hlt⟩
        · cases hnone
        · have hs''eq : s'' = s' := Option.some.inj hs''.symm
          rw [hs''eq, cloneTwoStage_womenRank_lt_iff] at hlt
          rcases hlt with hult | ⟨heq, _⟩
          · rw [I.stage1ManyToOne_resRank_some hwW₁, I.stage1ManyToOne_resRank_some hwW₁]
            exact hs'u' ▸ hult
          · exact absurd (hs'u'.symm.trans heq.symm) hu'ne
    · rcases hpu with hnone | ⟨w', hw', hmlt⟩
      · left
        rw [liftClone_apply, List.getElem?_eq_none_iff, length_admittedList] at hnone
        have hlt_cap := (seatIdx I.cap s).isLt
        change (A.residents (seatUniv I.cap s)).card < I.cap (seatUniv I.cap s)
        omega
      · right
        have hw'A : A.hospital w' = some u :=
          (mem_admittedList_iff I A u w').1 (List.mem_of_getElem? hw')
        have hw'W₁ : w' ∈ I.W₁ := (I.mem_stage1ManyToOne_resPref_iff w' u).1 (hA.2.1 w' u hw'A).1
        refine ⟨w', ManyToOneMatching.mem_residents.2 hw'A, ?_⟩
        rw [I.stage1ManyToOne_hospRank_lt_iff u hwW₁ hw'W₁]
        simpa [cloneTwoStage_menRank] using hmlt

/-- Any stage-2 stable `ManyToOneMatching` lifts to a stage-2 stable matching of the cloned
instance (`main.tex:450`). -/
theorem isStage2Stable_liftClone {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {A : ManyToOneMatching n m} (hA : I.IsStage2Stable A) :
    I.cloneTwoStage.IsStage2Stable (liftClone I A) := by
  have hproj : projectClone I.cap (liftClone I A) = A := projectClone_liftClone I A hA.1
  intro s w ⟨_, hpu, hwu⟩
  let u := seatUniv I.cap s
  have hne_u : A.hospital w ≠ some u := by
    intro hAw
    have hsym : (liftClone I A).symm w ≠ none := by
      intro hnone
      have hEq := congrArg (fun M => M.hospital w) hproj
      simp [projectClone_hospital, hnone, hAw] at hEq
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hsym)
    have hs'u : seatUniv I.cap s' = u := by
      have hEq := congrArg (fun M => M.hospital w) hproj
      simpa [projectClone_hospital, hs', hAw] using hEq
    rw [hs'] at hwu
    rcases hwu with hnone | ⟨s'', hs'', hlt⟩
    · cases hnone
    · have hs''eq : s'' = s' := Option.some.inj hs''.symm
      rw [hs''eq, cloneTwoStage_womenRank_lt_iff] at hlt
      rcases hlt with hult | ⟨_, hidx_lt⟩
      · exact lt_irrefl _ (hs'u ▸ hult)
      · have hs'_get : (admittedList I A u)[(seatIdx I.cap s').val]? = some w := by
          have hget := (liftClone I A).eq_some_iff.1 hs'
          rw [liftClone_apply] at hget
          exact (congrArg (fun v => (admittedList I A v)[(seatIdx I.cap s').val]?)
            hs'u).symm.trans hget
        obtain ⟨hl', hg'⟩ := List.getElem?_eq_some_iff.1 hs'_get
        have hl : (seatIdx I.cap s).val < (admittedList I A u).length := lt_trans hidx_lt hl'
        have hMs : liftClone I A s = some ((admittedList I A u)[(seatIdx I.cap s).val]'hl) := by
          rw [liftClone_apply]
          exact List.getElem?_eq_some_iff.2 ⟨hl, rfl⟩
        rcases hpu with hnone | ⟨w', hw', hmlt⟩
        · simp [hMs] at hnone
        · have hw'eq : w' = (admittedList I A u)[(seatIdx I.cap s).val]'hl :=
            Option.some.inj (hw'.symm.trans hMs)
          rw [hw'eq, cloneTwoStage_menRank] at hmlt
          have hord := admittedList_rank_lt I A u hl' hidx_lt
          rw [hg'] at hord
          exact lt_asymm hord hmlt
  refine hA.2.2 w u ⟨?_, I.prefs.mem_toIncomplete_propPref u w, ?_⟩
  · cases hAw : A.hospital w with
    | none =>
      rw [I.stage2ManyToOne_resRank_some, I.stage2ManyToOne_resRank_none]
      exact (I.prefs.womenRank w u).isLt
    | some u' =>
      have hu'ne : u' ≠ u := fun heq => hne_u (heq ▸ hAw)
      have hsym : (liftClone I A).symm w ≠ none := by
        intro hnone
        have hEq := congrArg (fun M => M.hospital w) hproj
        simp [projectClone_hospital, hnone, hAw] at hEq
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hsym)
      have hs'u' : seatUniv I.cap s' = u' := by
        have hEq := congrArg (fun M => M.hospital w) hproj
        simpa [projectClone_hospital, hs', hAw] using hEq
      rw [hs'] at hwu
      rcases hwu with hnone | ⟨s'', hs'', hlt⟩
      · cases hnone
      · have hs''eq : s'' = s' := Option.some.inj hs''.symm
        rw [hs''eq, cloneTwoStage_womenRank_lt_iff] at hlt
        rcases hlt with hult | ⟨heq, _⟩
        · rw [I.stage2ManyToOne_resRank_some, I.stage2ManyToOne_resRank_some]
          exact hs'u' ▸ hult
        · exact absurd (hs'u'.symm.trans heq.symm) hu'ne
  · rcases hpu with hnone | ⟨w', hw', hmlt⟩
    · left
      rw [liftClone_apply, List.getElem?_eq_none_iff, length_admittedList] at hnone
      have hlt_cap := (seatIdx I.cap s).isLt
      change (A.residents (seatUniv I.cap s)).card < I.cap (seatUniv I.cap s)
      omega
    · right
      have hw'A : A.hospital w' = some u :=
        (mem_admittedList_iff I A u w').1 (List.mem_of_getElem? hw')
      refine ⟨w', ManyToOneMatching.mem_residents.2 hw'A, ?_⟩
      rw [I.stage2ManyToOne_hospRank, I.stage2ManyToOne_hospRank]
      simpa [cloneTwoStage_menRank] using hmlt

/-- Student-dominance on stage-1 stable `ManyToOneMatching`s implies men-dominance of their
canonical seat-ordered lifts in the cloned stage-1 instance. -/
theorem menDominates_liftClone_of_studentDominates {m n : ℕ}
    (I : TwoStageUnivAdmissionInstance m n) {A₁ A'₁ : ManyToOneMatching n m}
    (hA₁ : I.IsStage1Stable A₁) (hA'₁ : I.IsStage1Stable A'₁)
    (hsdom : StudentDominates I.stage1ManyToOne A₁ A'₁) :
    MenDominates I.cloneTwoStage.stage1 (liftClone I A'₁) (liftClone I A₁) := by
  have hM₁ := isStage1Stable_liftClone I hA₁
  have hM'₁ := isStage1Stable_liftClone I hA'₁
  rw [I.cloneTwoStage.stage1_menDominates_iff hM'₁ hM₁]
  intro s
  let u := seatUniv I.cap s
  let idx := (seatIdx I.cap s).val
  by_contra hgt
  rw [not_le] at hgt
  -- Then `liftClone I A₁ s = some w` and `liftClone I A'₁ s` is either `none` or strictly worse.
  cases h1 : liftClone I A₁ s with
  | none =>
    rw [h1] at hgt
    exact not_lt_of_ge (I.cloneTwoStage.prefs.toIncomplete.propRank_le_propRank_none s _) hgt
  | some w =>
    have h1get : (admittedList I A₁ u)[idx]? = some w := h1
    obtain ⟨hl1, hg1⟩ := List.getElem?_eq_some_iff.1 h1get
    -- Consider the `idx + 1` best students of `u` under `A₁`.
    let prefS : Finset (Fin n) :=
      (A₁.residents u).filter fun x => I.prefs.menRank u x ≤ I.prefs.menRank u w
    have hcard_prefS : idx + 1 ≤ prefS.card := by
      have hcard_fin : (Finset.univ : Finset (Fin (idx + 1))).card = idx + 1 := by simp
      rw [← hcard_fin]
      refine Finset.card_le_card_of_injOn
        (fun i : Fin (idx + 1) => (admittedList I A₁ u)[i.val]'(by omega)) ?_ ?_
      · intro i _
        rw [Finset.mem_coe, Finset.mem_filter, ManyToOneMatching.mem_residents]
        have hmem : (admittedList I A₁ u)[i.val]'(by omega) ∈ admittedList I A₁ u :=
          List.getElem_mem _
        refine ⟨(mem_admittedList_iff I A₁ u _).1 hmem, ?_⟩
        by_cases hieq : i.val = idx
        · dsimp only
          have heq : (admittedList I A₁ u)[i.val]'(by omega) = w := by
            simpa [hieq] using hg1
          rw [heq]
        · have hilt : i.val < idx := by omega
          exact le_of_lt (hg1 ▸ admittedList_rank_lt I A₁ u hl1 hilt)
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_admittedList I A₁ u)).1 hEq)
    -- If every `x ∈ prefS` belonged to `A'₁.residents u`, then `liftClone I A'₁ s` would be `≤ w`.
    have hex_out : ∃ x ∈ prefS, x ∉ A'₁.residents u := by
      by_contra hall
      push Not at hall
      let prefS' : Finset (Fin n) :=
        (A'₁.residents u).filter fun x => I.prefs.menRank u x ≤ I.prefs.menRank u w
      have hsub : prefS ⊆ prefS' := fun x hx =>
        Finset.mem_filter.2 ⟨hall x hx, (Finset.mem_filter.1 hx).2⟩
      have hcard' : idx + 1 ≤ prefS'.card := hcard_prefS.trans (Finset.card_le_card hsub)
      have hlen' : idx < (admittedList I A'₁ u).length := by
        rw [length_admittedList]
        have hle : prefS'.card ≤ (A'₁.residents u).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have h2 : liftClone I A'₁ s = some ((admittedList I A'₁ u)[idx]'hlen') := by
        rw [liftClone_apply]
        exact List.getElem?_eq_some_iff.2 ⟨hlen', rfl⟩
      rw [h1, h2, I.cloneTwoStage.stage2_propRank_some, I.cloneTwoStage.stage2_propRank_some,
        cloneTwoStage_menRank, cloneTwoStage_menRank] at hgt
      -- Every `x ∈ prefS'` must occur at index `< idx` in `admittedList I A'₁ u`!
      have hcard_lt : prefS'.card ≤ idx := by
        have hcard_fin : (Finset.univ.image (some : Fin idx → Option (Fin idx))).card = idx := by
          rw [Finset.card_image_of_injective _ (Option.some_injective (Fin idx)), Finset.card_univ,
            Fintype.card_fin]
        rw [← hcard_fin]
        have hinj : ∀ x ∈ prefS', ∃ j : Fin idx,
            (admittedList I A'₁ u)[j.val]'(lt_trans j.isLt hlen') = x := by
          intro x hx
          have hxmem : x ∈ admittedList I A'₁ u :=
            (mem_admittedList_iff I A'₁ u x).2
              (ManyToOneMatching.mem_residents.1 (Finset.mem_filter.1 hx).1)
          obtain ⟨j, hj_lt, hj_get⟩ := List.mem_iff_getElem.1 hxmem
          have hjlt_idx : j < idx := by
            by_contra hge
            have hle_j : idx ≤ j := not_lt.1 hge
            have hrank_x : I.prefs.menRank u x ≤ I.prefs.menRank u w := (Finset.mem_filter.1 hx).2
            rcases eq_or_lt_of_le hle_j with rfl | hidx_lt
            · rw [hj_get] at hgt
              exact not_lt_of_ge hrank_x hgt
            · have hord := admittedList_rank_lt I A'₁ u hj_lt hidx_lt
              rw [hj_get] at hord
              exact not_lt_of_ge hrank_x (lt_trans hgt hord)
          exact ⟨⟨j, hjlt_idx⟩, hj_get⟩
        refine Finset.card_le_card_of_injOn
          (fun x => if hx : x ∈ prefS' then some (hinj x hx).choose else none) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe] at hx ⊢
          simp only [hx, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(hinj x hx).choose, rfl⟩
        · intro x₁ hx₁ x₂ hx₂ hEq
          dsimp only at hEq
          simp only [Finset.mem_coe] at hx₁ hx₂
          simp only [hx₁, hx₂, ↓reduceDIte, Option.some.injEq] at hEq
          have h1e := (hinj x₁ hx₁).choose_spec
          have h2e := (hinj x₂ hx₂).choose_spec
          rw [← h1e, ← h2e]
          congr 1
          exact congrArg Fin.val hEq
      omega
    -- Pick `x ∈ prefS \ A'₁.residents u`: then `(x, u)` blocks `A'₁`!
    obtain ⟨x, hxS, hx_not⟩ := hex_out
    have hxA₁ : A₁.hospital x = some u :=
      ManyToOneMatching.mem_residents.1 (Finset.mem_filter.1 hxS).1
    have hx_rank : I.prefs.menRank u x ≤ I.prefs.menRank u w := (Finset.mem_filter.1 hxS).2
    have hxW₁ : x ∈ I.W₁ := (I.mem_stage1ManyToOne_resPref_iff x u).1 (hA₁.2.1 x u hxA₁).1
    have hx_ne : A'₁.hospital x ≠ some u := fun h => hx_not (ManyToOneMatching.mem_residents.2 h)
    have hdom_x := hsdom x
    rw [hxA₁] at hdom_x
    have hx_res_lt : I.stage1ManyToOne.resRank x (some u) <
        I.stage1ManyToOne.resRank x (A'₁.hospital x) := by
      refine lt_of_le_of_ne hdom_x fun heq => hx_ne ?_
      exact I.stage1ManyToOne.eq_of_resRank_eq ((I.mem_stage1ManyToOne_resPref_iff x u).2 hxW₁) heq
    refine hA'₁.2.2 x u ⟨hx_res_lt, (I.mem_stage1ManyToOne_hospPref_iff u x).2 hxW₁, ?_⟩
    cases h2 : liftClone I A'₁ s with
    | none =>
      left
      rw [liftClone_apply, List.getElem?_eq_none_iff, length_admittedList] at h2
      have hlt_cap := (seatIdx I.cap s).isLt
      change (A'₁.residents (seatUniv I.cap s)).card < I.cap (seatUniv I.cap s)
      omega
    | some w' =>
      right
      have hw'A' : A'₁.hospital w' = some u :=
        (mem_admittedList_iff I A'₁ u w').1 (List.mem_of_getElem? h2)
      have hw'W₁ : w' ∈ I.W₁ := (I.mem_stage1ManyToOne_resPref_iff w' u).1 (hA'₁.2.1 w' u hw'A').1
      rw [h1, h2, I.cloneTwoStage.stage2_propRank_some, I.cloneTwoStage.stage2_propRank_some,
        cloneTwoStage_menRank, cloneTwoStage_menRank] at hgt
      refine ⟨w', ManyToOneMatching.mem_residents.2 hw'A', ?_⟩
      rw [I.stage1ManyToOne_hospRank_lt_iff u hxW₁ hw'W₁]
      exact lt_of_le_of_lt hx_rank hgt

/-! ### University-Admission Dominance Property (`main.tex:461-470`) -/

/-- **University-Admission Dominance Property (cloned-matching form, `main.tex:461-470`)**:
using the same `combinedMatching` construction on `I.cloneTwoStage`, every student whose assigned
university changes between `projectClone M'₁` and `projectClone M'₂` also changed university
between `projectClone M₁` and `projectClone M₂`. -/
theorem univAdmission_dominance_cloned {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {M₁ M'₁ M₂ : PartialMatching I.totalCap n}
    (hM₁ : I.cloneTwoStage.IsStage1Stable M₁)
    (hM'₁ : I.cloneTwoStage.IsStage1Stable M'₁)
    (hM₂ : I.cloneTwoStage.IsStage2Stable M₂)
    (hdom : MenDominates I.cloneTwoStage.stage1 M'₁ M₁) :
    let M'₂ := combinedMatching I.cloneTwoStage hM'₁ hM₂
    I.IsStage2Stable (projectClone I.cap M'₂) ∧
    univDivorces (projectClone I.cap M'₁) (projectClone I.cap M'₂) ⊆
      univDivorces (projectClone I.cap M₁) (projectClone I.cap M₂) ∧
    univDivorceCount (projectClone I.cap M'₁) (projectClone I.cap M'₂) ≤
      univDivorceCount (projectClone I.cap M₁) (projectClone I.cap M₂) := by
  intro M'₂
  have hM'₂_st : I.cloneTwoStage.IsStage2Stable M'₂ :=
    isStage2Stable_combinedMatching I.cloneTwoStage hM'₁ hM₂
  have hsub : univDivorces (projectClone I.cap M'₁) (projectClone I.cap M'₂) ⊆
      univDivorces (projectClone I.cap M₁) (projectClone I.cap M₂) := by
    intro w hw
    rw [mem_univDivorces, projectClone_hospital, projectClone_hospital] at hw ⊢
    obtain ⟨hsome, hne⟩ := hw
    have hM'₁w_some : (M'₁.symm w).isSome := by
      cases h : M'₁.symm w <;> simp [h] at hsome ⊢
    obtain ⟨s'₁, hs'₁⟩ := Option.isSome_iff_exists.1 hM'₁w_some
    have hsame1 := I.cloneTwoStage.stage1.matchedReceivers_eq_of_isStable hM'₁ hM₁
    have hM₁w_some : (M₁.symm w).isSome := by
      have hmem : w ∈ PartialMatching.matchedReceivers M'₁ :=
        PartialMatching.mem_matchedReceivers.2 hM'₁w_some
      rw [hsame1, PartialMatching.mem_matchedReceivers] at hmem
      exact hmem
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.1 hM₁w_some
    refine ⟨by simp [hs₁], ?_⟩
    cases hM'₂w : M'₂.symm w with
    | none =>
      have hsame2 := matchedReceivers_combinedMatching I.cloneTwoStage hM'₁ hM₂
      have hM₂w : M₂.symm w = none := by
        have hEq := congrArg (w ∈ ·) hsame2
        rw [PartialMatching.mem_matchedReceivers, PartialMatching.mem_matchedReceivers,
          hM'₂w] at hEq
        exact Option.not_isSome_iff_eq_none.1 (by simp [← hEq])
      simp [hs₁, hM₂w]
    | some s'₂ =>
      have huniv_ne : seatUniv I.cap s'₁ ≠ seatUniv I.cap s'₂ := by
        intro hEq
        exact hne (by simp [hs'₁, hM'₂w, hEq])
      have hs_ne : s'₁ ≠ s'₂ := fun h => huniv_ne (congrArg (seatUniv I.cap) h)
      obtain ⟨hM₂w, hpref_clone⟩ :=
        combinedMatching_woman_divorce_pref I.cloneTwoStage hM'₁ hM₂ hs'₁ hM'₂w hs_ne
      -- Since `seatUniv s'₁ ≠ seatUniv s'₂`, `w` strictly prefers university `seatUniv s'₁` to
      -- `seatUniv s'₂` (`main.tex:468`).
      have hpref_univ : I.prefs.womenRank w (seatUniv I.cap s'₁) <
          I.prefs.womenRank w (seatUniv I.cap s'₂) := by
        rcases (cloneTwoStage_womenRank_lt_iff I w s'₁ s'₂).1 hpref_clone with hlt | ⟨heq, _⟩
        · exact hlt
        · exact absurd heq huniv_ne
      -- By opposing interests, `w` weakly prefers `s₁` to `s'₁`, hence weakly prefers
      -- `seatUniv s₁` to `seatUniv s'₁` (`main.tex:468`).
      have hwdom := womenDominates_of_menDominates hM'₁.1 hM₁ hdom w
      have hwW₁ : w ∈ I.cloneTwoStage.W₁ :=
        (((I.cloneTwoStage.prefs.isStable_restrict_iff M'₁).1 hM'₁).1 s'₁ w
          (M'₁.eq_some_iff.1 hs'₁)).2
      rw [hs₁, hs'₁, I.cloneTwoStage.stage1_recvRank_le_iff hwW₁] at hwdom
      have hle_univ : I.prefs.womenRank w (seatUniv I.cap s₁) ≤
          I.prefs.womenRank w (seatUniv I.cap s'₁) := by
        by_contra hgt
        rw [not_le] at hgt
        have hlt_clone : I.cloneTwoStage.prefs.womenRank w s'₁ <
            I.cloneTwoStage.prefs.womenRank w s₁ :=
          (cloneTwoStage_womenRank_lt_iff I w s'₁ s₁).2 (Or.inl hgt)
        exact not_lt_of_ge hwdom hlt_clone
      have hne_univ : seatUniv I.cap s₁ ≠ seatUniv I.cap s'₂ :=
        fun hEq => not_lt_of_ge hle_univ (hEq ▸ hpref_univ)
      simp [hs₁, hM₂w, hne_univ]
  exact ⟨isStage2Stable_projectClone I hM'₂_st, hsub, Finset.card_le_card hsub⟩

/-- **University-Admission Dominance Property (pure `ManyToOneMatching` form, `main.tex:461-470`)**:
for any stage-1/stage-2 stable assignments `(A₁, A₂)` and any stage-1 stable `A'₁` that
university-dominates `A₁` (equivalently `StudentDominates I.stage1ManyToOne A₁ A'₁`), there exists
a stage-2 stable assignment `A'₂` such that every student whose university changes in `(A'₁, A'₂)`
also changes university in `(A₁, A₂)`, hence `univDivorceCount A'₁ A'₂ ≤ univDivorceCount A₁ A₂`. -/
theorem univAdmission_dominance {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {A₁ A'₁ A₂ : ManyToOneMatching n m}
    (hA₁ : I.IsStage1Stable A₁) (hA₂ : I.IsStage2Stable A₂) (hA'₁ : I.IsStage1Stable A'₁)
    (hsdom : StudentDominates I.stage1ManyToOne A₁ A'₁) :
    ∃ A'₂ : ManyToOneMatching n m,
      I.IsStage2Stable A'₂ ∧
      univDivorces A'₁ A'₂ ⊆ univDivorces A₁ A₂ ∧
      univDivorceCount A'₁ A'₂ ≤ univDivorceCount A₁ A₂ := by
  have hM₁ := isStage1Stable_liftClone I hA₁
  have hM'₁ := isStage1Stable_liftClone I hA'₁
  have hM₂ := isStage2Stable_liftClone I hA₂
  have hdom := menDominates_liftClone_of_studentDominates I hA₁ hA'₁ hsdom
  obtain ⟨hst, hsub, hle⟩ := univAdmission_dominance_cloned I hM₁ hM'₁ hM₂ hdom
  rw [projectClone_liftClone I A₁ hA₁.1, projectClone_liftClone I A'₁ hA'₁.1,
    projectClone_liftClone I A₂ hA₂.1] at hsub hle
  exact ⟨_, hst, hsub, hle⟩

/-! ### Generalized `Opt-2-Stage` for University Admission (`main.tex:458`) -/

/-- Stage-2 weight function for university admission (`main.tex:458`): assign weight `1` to every
cloned pair `(u_j^ℓ, w_i)` whenever student `w_i` was assigned to university `u_j` in `A₁`, and
`0` otherwise. -/
@[expose] def opt2StageUnivWeight {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A₁ : ManyToOneMatching n m) : Fin I.totalCap → Fin n → ℤ :=
  fun s w => if A₁.hospital w = some (seatUniv I.cap s) then 1 else 0

/-- The weight of a cloned stage-2 matching `M₂` under `opt2StageUnivWeight I A₁` equals the exact
number of students assigned to the same university in `A₁` and `projectClone I.cap M₂`. -/
theorem matchingWeight_opt2StageUnivWeight {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    (A₁ : ManyToOneMatching n m) (M₂ : PartialMatching I.totalCap n) :
    matchingWeight (opt2StageUnivWeight I A₁) M₂ =
      ((univPreserved A₁ (projectClone I.cap M₂)).card : ℤ) := by
  have hsum_eq : matchingWeight (opt2StageUnivWeight I A₁) M₂ =
      ∑ s : Fin I.totalCap,
        if ∃ w, M₂ s = some w ∧ A₁.hospital w = some (seatUniv I.cap s) then (1 : ℤ) else 0 :=
    matchingWeight_ite_one_zero (fun s w => A₁.hospital w = some (seatUniv I.cap s)) M₂
  rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  refine Finset.card_bij
    (fun s hs => (M₂ s).get (by
      obtain ⟨w, hw, _⟩ := (Finset.mem_filter.1 hs).2
      simp [hw]))
    (fun s hs => ?_)
    (fun s₁ hs₁ s₂ hs₂ hEq => ?_)
    (fun w hw => ?_)
  · obtain ⟨w, hw, hAw⟩ := (Finset.mem_filter.1 hs).2
    have hget : (M₂ s).get (by simp [hw]) = w := Option.some.inj ((Option.some_get _).trans hw)
    rw [hget, mem_univPreserved, projectClone_hospital, M₂.eq_some_iff.2 hw, Option.map_some]
    exact ⟨by simp [hAw], hAw⟩
  · obtain ⟨w₁, hw₁, _⟩ := (Finset.mem_filter.1 hs₁).2
    obtain ⟨w₂, hw₂, _⟩ := (Finset.mem_filter.1 hs₂).2
    have h1 : (M₂ s₁).get (by simp [hw₁]) = w₁ := Option.some.inj ((Option.some_get _).trans hw₁)
    have h2 : (M₂ s₂).get (by simp [hw₂]) = w₂ := Option.some.inj ((Option.some_get _).trans hw₂)
    exact M₂.inj hw₁ ((h1.symm.trans (hEq.trans h2)) ▸ hw₂)
  · obtain ⟨hAw_some, hEq⟩ := mem_univPreserved.1 hw
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hAw_some
    rw [hu, projectClone_hospital, eq_comm, Option.map_eq_some_iff] at hEq
    obtain ⟨s, hs, hsu⟩ := hEq
    have hMs : M₂ s = some w := M₂.eq_some_iff.1 hs
    refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hMs, hsu.symm ▸ hu⟩, ?_⟩
    exact Option.some.inj ((Option.some_get _).trans hMs)

/-- Stage 1 of generalized `Opt-2-Stage` for university admission (`main.tex:458`):
university-optimal (cloned men-optimal) stable assignment. -/
def opt2StageUnivStage1 {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n) :
    ManyToOneMatching n m :=
  projectClone I.cap (opt2StageStage1 I.cloneTwoStage)

/-- Stage 2 of generalized `Opt-2-Stage` for university admission (`main.tex:458`): maximum-weight
stable matching in the cloned instance putting weight `1` on all seats of each student's stage-1
university, projected back to a `ManyToOneMatching`. -/
def opt2StageUnivStage2 {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n) :
    ManyToOneMatching n m :=
  projectClone I.cap
    (maxWeightStableMatching I.cloneTwoStage.stage2
      (opt2StageUnivWeight I (opt2StageUnivStage1 I)))

theorem isStage1Stable_opt2StageUnivStage1 {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n) :
    I.IsStage1Stable (opt2StageUnivStage1 I) :=
  isStage1Stable_projectClone I (isStage1Stable_opt2StageStage1 I.cloneTwoStage)

theorem isStage2Stable_opt2StageUnivStage2 {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n) :
    I.IsStage2Stable (opt2StageUnivStage2 I) :=
  isStage2Stable_projectClone I
    ((I.cloneTwoStage.isStage2Stable_iff _).2 (isStable_maxWeightStableMatching _ _))

/-- **Section 4.1 Optimality Theorem (`main.tex:458-470`)**: generalized `Opt-2-Stage` outputs an
optimal solution `(A*₁, A*₂)` to the 2-stage university-admission problem, minimizing the number of
students whose assigned university changes between stages 1 and 2. -/
theorem opt2StageUniv_isOptimal {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n)
    {A₁ A₂ : ManyToOneMatching n m} (hA₁ : I.IsStage1Stable A₁) (hA₂ : I.IsStage2Stable A₂) :
    univDivorceCount (opt2StageUnivStage1 I) (opt2StageUnivStage2 I) ≤
      univDivorceCount A₁ A₂ := by
  have hM₁ := isStage1Stable_liftClone I hA₁
  have hM₂ := isStage2Stable_liftClone I hA₂
  have hMstar₁ := isStage1Stable_opt2StageStage1 I.cloneTwoStage
  have hdom : MenDominates I.cloneTwoStage.stage1
      (opt2StageStage1 I.cloneTwoStage) (liftClone I A₁) :=
    I.cloneTwoStage.menDominates_stage1MenOptimal hM₁
  let M'₂ := combinedMatching I.cloneTwoStage hMstar₁ hM₂
  have hM'₂_st : I.cloneTwoStage.IsStage2Stable M'₂ :=
    isStage2Stable_combinedMatching I.cloneTwoStage hMstar₁ hM₂
  have ⟨_, _, hdom_div⟩ := univAdmission_dominance_cloned I hM₁ hMstar₁ hM₂ hdom
  rw [projectClone_liftClone I A₁ hA₁.1, projectClone_liftClone I A₂ hA₂.1] at hdom_div
  have hw_le : matchingWeight (opt2StageUnivWeight I (opt2StageUnivStage1 I)) M'₂ ≤
      matchingWeight (opt2StageUnivWeight I (opt2StageUnivStage1 I))
        (maxWeightStableMatching I.cloneTwoStage.stage2
          (opt2StageUnivWeight I (opt2StageUnivStage1 I))) :=
    matchingWeight_le_maxWeightStableMatching I.cloneTwoStage.stage2
      I.cloneTwoStage.prefs.nodup_toIncomplete_propPref
      I.cloneTwoStage.prefs.nodup_toIncomplete_recvPref _
      ((I.cloneTwoStage.isStage2Stable_iff M'₂).1 hM'₂_st)
  rw [matchingWeight_opt2StageUnivWeight, matchingWeight_opt2StageUnivWeight] at hw_le
  have hpres : (univPreserved (opt2StageUnivStage1 I) (projectClone I.cap M'₂)).card ≤
      (univPreserved (opt2StageUnivStage1 I) (opt2StageUnivStage2 I)).card :=
    Int.ofNat_le.1 hw_le
  have hopt : univDivorceCount (opt2StageUnivStage1 I) (opt2StageUnivStage2 I) ≤
      univDivorceCount (opt2StageUnivStage1 I) (projectClone I.cap M'₂) :=
    univDivorceCount_le_iff_card_preserved_ge.2 hpres
  exact hopt.trans hdom_div

/-- Polynomial complexity bound for generalized `Opt-2-Stage` on university admission:
Edmonds–Karp executes at most `(totalCap * n + 2) ^ 3` augmentations. -/
theorem opt2StageUniv_complexity_le {m n : ℕ} (I : TwoStageUnivAdmissionInstance m n) :
    (edmondsKarpDense (picardNetwork I.cloneTwoStage.stage2
      (opt2StageUnivWeight I (opt2StageUnivStage1 I)))).augmentations ≤
      (I.totalCap * n + 2) ^ 3 :=
  maxWeightStableMatching_augmentations_le I.cloneTwoStage.stage2
    I.cloneTwoStage.prefs.nodup_toIncomplete_propPref _

/-! ### Concrete non-vacuity witness with a multi-seat university (`cap 0 = 2`, `cap 1 = 1`) -/

private def univWitnessInstance : TwoStageUnivAdmissionInstance 2 4 where
  prefs :=
    { menPref := fun _ => 1
      womenPref := fun _ => 1 }
  cap := fun u => if u = 0 then 2 else 1
  W₁ := {0, 1, 2}

/-- Concrete non-vacuity witness for Section 4.1 (`cap 0 = 2`, `cap 1 = 1`, `n = 4`):
generalized `Opt-2-Stage` produces stage-1 and stage-2 stable `ManyToOneMatching`s with
`univDivorceCount = 0` on an instance with a strictly multi-seat university (`cap 0 = 2`). -/
theorem opt2StageUniv_nonvacuity_witness :
    ∃ (I : TwoStageUnivAdmissionInstance 2 4),
      I.cap 0 = 2 ∧ I.cap 1 = 1 ∧
      I.IsStage1Stable (opt2StageUnivStage1 I) ∧
      I.IsStage2Stable (opt2StageUnivStage2 I) ∧
      univDivorceCount (opt2StageUnivStage1 I) (opt2StageUnivStage2 I) = 0 := by
  let A : ManyToOneMatching 4 2 :=
    ⟨fun w => if w.val < 2 then some 0 else if w.val = 2 then some 1 else none⟩
  have hA1 : univWitnessInstance.IsStage1Stable A := by
    unfold TwoStageUnivAdmissionInstance.IsStage1Stable; decide
  have hA2 : univWitnessInstance.IsStage2Stable A := by
    unfold TwoStageUnivAdmissionInstance.IsStage2Stable; decide
  have hdiv0 : univDivorceCount A A = 0 := by decide
  have hle := opt2StageUniv_isOptimal univWitnessInstance hA1 hA2
  exact ⟨univWitnessInstance, rfl, rfl,
    isStage1Stable_opt2StageUnivStage1 univWitnessInstance,
    isStage2Stable_opt2StageUnivStage2 univWitnessInstance, by omega⟩

end Papers.arxiv_2207_02057
