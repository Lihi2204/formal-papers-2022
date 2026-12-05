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

public import Papers.arxiv_2207_02057.Defs
public import Papers.arxiv_2207_02057.Dominance
public import Papers.arxiv_2207_02057.MaxWeight
public import Papers.arxiv_2207_02057.OptTwoStage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 4.2: Men Leaving (`2-L-SMP` and `2-LA-SMP`), Lemma 5, and Theorem 2

Formalizes Section 4.2 (`main.tex:473-499`) of E. Bampis, B. Escoffier, and P. Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`): the reduction from `2-LA-SMP` (and
`2-L-SMP`) to `2-A-SMP` by adding one dummy woman `w̄ᵢ` per leaving man `ūᵢ ∈ U₁ \ U₂` with
mutually top-ranked preferences, establishing **Lemma 5** (`main.tex:486-488`), the `2-LA-SMP`
dominance property, and **Theorem 2** (`main.tex:497-499`).

## Main definitions

* `leavingMenList`, `laToArrival`: computable reduction from `TwoStageLAInstance m n` to
  `TwoStageArrivalInstance m (n + k)` where `k = |U₁ \ U₂|` (`main.tex:479-484`).
* `unionBar`, `restrictLA`: bijection `M₂ ↦ M₂ ∪ M̄` between stage-2 stable matchings of `I` and
  `laToArrival I` (`main.tex:485-493`).
* `opt2StageLAStage1`, `opt2StageLAStage2`, `opt2StageLeavingStage1`, `opt2StageLeavingStage2`:
  `Opt-2-Stage` on `2-LA-SMP` and `2-L-SMP`.
* `OnlineTwoStageLAAlg`, `opt2StageLAOnlineAlg`: type-enforced online algorithm model for
  `2-LA-SMP` where stage 1 receives only `CompleteInstance m n₁`.

## Main results

* `isStage2Stable_la_iff_unionBar`, `isStage2Stable_leaving_iff_unionBar`: **Lemma 5**
  (`main.tex:486-495`), exact stability equivalence for `M₂ ↦ M₂ ∪ M̄`.
* `divorceCount_unionBar`: exact divorce preservation under the reduction (`main.tex:493`).
* `dominance_property_la`: Dominance Property for `2-LA-SMP`.
* `opt2StageLA_isOptimal`, `opt2StageLeaving_isOptimal`, `opt2StageLAOnlineAlg_isOptimal`:
  **Theorem 2** (`main.tex:497-499`), optimality of `Opt-2-Stage` for `2-LA-SMP` and `2-L-SMP`.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Permutation helpers for placing dummy women after or before original women -/

/-- Concatenate `σ : Perm (Fin a)` before `τ : Perm (Fin b)` on `Fin (a + b)`. -/
private def appendPermLA {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  (finSumFinEquiv (m := a) (n := b)).symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

private theorem appendPermLA_symm_castAdd {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (x : Fin a) :
    (appendPermLA σ τ).symm (Fin.castAdd b x) = Fin.castAdd b (σ.symm x) := by
  simp [appendPermLA, finSumFinEquiv_symm_apply_castAdd]

private theorem appendPermLA_symm_natAdd {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (y : Fin b) :
    (appendPermLA σ τ).symm (Fin.natAdd a y) = Fin.natAdd a (τ.symm y) := by
  simp [appendPermLA, finSumFinEquiv_symm_apply_natAdd]

/-- Place `τ : Perm (Fin b)` (mapped to `Fin.natAdd a _`) strictly BEFORE `σ : Perm (Fin a)`
(mapped to `Fin.castAdd b _`) on `Fin (a + b)`: rank `0..b-1` are dummy indices ordered by `τ`,
and rank `b..b+a-1` are original indices ordered by `σ`. -/
private def prependDummyPerm {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  let eFlip : Fin b ⊕ Fin a ≃ Fin (a + b) := (Equiv.sumComm (Fin b) (Fin a)).trans finSumFinEquiv
  (finCongr (Nat.add_comm a b)).trans <|
    (finSumFinEquiv (m := b) (n := a)).symm.trans <|
      (Equiv.sumCongr τ σ).trans eFlip

private theorem prependDummyPerm_symm_natAdd {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (y : Fin b) :
    ((prependDummyPerm σ τ).symm (Fin.natAdd a y)).val = (τ.symm y).val := by
  simp [prependDummyPerm, finSumFinEquiv_symm_apply_natAdd]

private theorem prependDummyPerm_symm_castAdd {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (x : Fin a) :
    ((prependDummyPerm σ τ).symm (Fin.castAdd b x)).val = b + (σ.symm x).val := by
  simp [prependDummyPerm, finSumFinEquiv_symm_apply_castAdd, Nat.add_comm]

/-! ### Computable reduction from `2-LA-SMP` to `2-A-SMP` (`main.tex:477-485`) -/

/-- Ordered duplicate-free list of leaving men `Ū = U₁ \ U₂` (`main.tex:477`). -/
@[expose] def leavingMenList {m n : ℕ} (I : TwoStageLAInstance m n) : List (Fin m) :=
  (List.finRange m).filter fun u => decide (u ∉ I.U₂)

theorem mem_leavingMenList_iff {m n : ℕ} (I : TwoStageLAInstance m n) (u : Fin m) :
    u ∈ leavingMenList I ↔ u ∉ I.U₂ := by
  simp [leavingMenList]

theorem nodup_leavingMenList {m n : ℕ} (I : TwoStageLAInstance m n) :
    (leavingMenList I).Nodup :=
  (List.nodup_finRange m).filter _

theorem length_leavingMenList {m n : ℕ} (I : TwoStageLAInstance m n) :
    (leavingMenList I).length = (Finset.univ \ I.U₂).card := by
  rw [← List.toFinset_card_of_nodup (nodup_leavingMenList I)]
  congr 1
  ext u
  simp [mem_leavingMenList_iff]

/-- Reduction `I ↦ I'` from `2-LA-SMP` to `2-A-SMP` (`main.tex:479-484`):
adds `k = |U₁ \ U₂|` dummy women `W̄` at stage 2 where each leaving man `ūᵢ` and dummy woman `w̄ᵢ`
rank each other first, while preserving all relative preferences among original agents. -/
def laToArrival {m n : ℕ} (I : TwoStageLAInstance m n) :
    TwoStageArrivalInstance m (n + (leavingMenList I).length) where
  prefs :=
    { menPref := fun u =>
        let L := leavingMenList I
        if hu : u ∈ L then
          let idx : Fin L.length := ⟨L.idxOf u, List.idxOf_lt_length_iff.2 hu⟩
          prependDummyPerm (I.prefs.menPref u) (Equiv.swap ⟨0, Nat.zero_lt_of_lt idx.isLt⟩ idx)
        else
          appendPermLA (I.prefs.menPref u) 1
      womenPref := fun w =>
        if hw : w.val < n then I.prefs.womenPref ⟨w.val, hw⟩
        else
          let i : Fin (leavingMenList I).length := ⟨w.val - n, by omega⟩
          have hm : 0 < m := Nat.zero_lt_of_lt ((leavingMenList I)[i.val]).isLt
          Equiv.swap ⟨0, hm⟩ ((leavingMenList I)[i.val]) }
  W₁ := I.W₁.map (Fin.castAddEmb (leavingMenList I).length)

private theorem laToArrival_menRank_castAdd_lt_iff {m n : ℕ} (I : TwoStageLAInstance m n)
    (u : Fin m) (w₁ w₂ : Fin n) :
    (laToArrival I).prefs.menRank u (Fin.castAdd (leavingMenList I).length w₁) <
      (laToArrival I).prefs.menRank u (Fin.castAdd (leavingMenList I).length w₂) ↔
      I.prefs.menRank u w₁ < I.prefs.menRank u w₂ := by
  simp only [laToArrival, CompleteInstance.menRank_mk]
  by_cases hu : u ∈ leavingMenList I
  · simp only [hu, ↓reduceDIte, Fin.lt_def, prependDummyPerm_symm_castAdd,
      Nat.add_lt_add_iff_left]
    rfl
  · simp only [hu, ↓reduceDIte, Fin.lt_def, appendPermLA_symm_castAdd, Fin.val_castAdd]
    rfl

private theorem laToArrival_womenRank_castAdd {m n : ℕ} (I : TwoStageLAInstance m n)
    (w : Fin n) (u : Fin m) :
    (laToArrival I).prefs.womenRank (Fin.castAdd (leavingMenList I).length w) u =
      I.prefs.womenRank w u := by
  rw [CompleteInstance.womenRank_eq_iff]
  simpa [laToArrival, w.isLt] using I.prefs.womenPref_womenRank w u

private theorem laToArrival_menRank_dummy_top {m n : ℕ} (I : TwoStageLAInstance m n)
    (i : Fin (leavingMenList I).length) :
    ((laToArrival I).prefs.menRank ((leavingMenList I)[i.val]) (Fin.natAdd n i)).val = 0 := by
  have hu : (leavingMenList I)[i.val] ∈ leavingMenList I := List.getElem_mem i.isLt
  have hidx : (leavingMenList I).idxOf ((leavingMenList I)[i.val]) = i.val :=
    (nodup_leavingMenList I).idxOf_getElem i.val i.isLt
  simp only [laToArrival, CompleteInstance.menRank_mk, hu, ↓reduceDIte,
    prependDummyPerm_symm_natAdd]
  have hfi : (⟨(leavingMenList I).idxOf ((leavingMenList I)[i.val]),
      List.idxOf_lt_length_iff.2 hu⟩ : Fin (leavingMenList I).length) = i := Fin.ext hidx
  rw [hfi, Equiv.symm_swap, Equiv.swap_apply_right]

private theorem laToArrival_womenRank_dummy_top {m n : ℕ} (I : TwoStageLAInstance m n)
    (i : Fin (leavingMenList I).length) :
    ((laToArrival I).prefs.womenRank (Fin.natAdd n i) ((leavingMenList I)[i.val])).val = 0 := by
  have hnot : ¬ n + i.val < n := by omega
  simp only [laToArrival, CompleteInstance.womenRank_mk, Fin.val_natAdd, hnot, ↓reduceDIte,
    Nat.add_sub_cancel_left]
  rw [Equiv.symm_swap, Equiv.swap_apply_right]

/-! ### Stage-1 and stage-2 bijection `M₂ ↦ M₂ ∪ M̄` (Lemma 5, `main.tex:486-495`) -/

/-- Lift a stage-2 matching `M₂` of `I` (with domain contained in `I.U₂`) to `M₂ ∪ M̄` on
`laToArrival I`, matching each leaving man `ūᵢ` to his dummy woman `w̄ᵢ` (`main.tex:485-487`). -/
def unionBar {m n : ℕ} (I : TwoStageLAInstance m n) (M₂ : PartialMatching m n) :
    PartialMatching m (n + (leavingMenList I).length) :=
  PartialMatching.ofInjOn
    (fun u =>
      if hu : u ∈ leavingMenList I then
        some (Fin.natAdd n ⟨(leavingMenList I).idxOf u, List.idxOf_lt_length_iff.2 hu⟩)
      else (M₂ u).map (Fin.castAdd (leavingMenList I).length))
    (fun u v w hu hv => by
      by_cases huL : u ∈ leavingMenList I <;> by_cases hvL : v ∈ leavingMenList I
      · simp only [huL, hvL, ↓reduceDIte, Option.some.injEq] at hu hv
        have hval := congrArg Fin.val (hu.trans hv.symm)
        simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hval
        exact (List.idxOf_inj huL).1 hval
      · simp only [huL, hvL, ↓reduceDIte, Option.map_eq_some_iff] at hu hv
        obtain ⟨w₀, -, hw₀⟩ := hv
        have hval := congrArg Fin.val ((Option.some.inj hu).trans hw₀.symm)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        have := w₀.isLt
        omega
      · simp only [huL, hvL, ↓reduceDIte, Option.map_eq_some_iff] at hu hv
        obtain ⟨w₀, -, hw₀⟩ := hu
        have hval := congrArg Fin.val ((Option.some.inj hv).trans hw₀.symm)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        have := w₀.isLt
        omega
      · simp only [huL, hvL, ↓reduceDIte, Option.map_eq_some_iff] at hu hv
        obtain ⟨w₁, h1, hw₁⟩ := hu
        obtain ⟨w₂, h2, hw₂⟩ := hv
        have h12 : w₁ = w₂ := Fin.ext (by simpa using congrArg Fin.val (hw₁.trans hw₂.symm))
        exact M₂.inj h1 (h12 ▸ h2))

theorem unionBar_apply_of_mem_U₂ {m n : ℕ} (I : TwoStageLAInstance m n)
    (M₂ : PartialMatching m n) {u : Fin m} (hu : u ∈ I.U₂) :
    unionBar I M₂ u = (M₂ u).map (Fin.castAdd (leavingMenList I).length) := by
  have hnot : u ∉ leavingMenList I := fun h => (mem_leavingMenList_iff I u).1 h hu
  simp [unionBar, hnot]

theorem unionBar_apply_leaving {m n : ℕ} (I : TwoStageLAInstance m n)
    (M₂ : PartialMatching m n) (i : Fin (leavingMenList I).length) :
    unionBar I M₂ ((leavingMenList I)[i.val]) = some (Fin.natAdd n i) := by
  have hu : (leavingMenList I)[i.val] ∈ leavingMenList I := List.getElem_mem i.isLt
  have hidx : (leavingMenList I).idxOf ((leavingMenList I)[i.val]) = i.val :=
    (nodup_leavingMenList I).idxOf_getElem i.val i.isLt
  simp only [unionBar, PartialMatching.ofInjOn_apply, hu, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext (by simp [hidx])

/-- Project a stage-2 matching of `laToArrival I` back to `I` by dropping the dummy pairs `M̄`. -/
def restrictLA {m n : ℕ} (I : TwoStageLAInstance m n)
    (Mtilde : PartialMatching m (n + (leavingMenList I).length)) : PartialMatching m n :=
  PartialMatching.ofInjOn
    (fun u =>
      if u ∈ I.U₂ then
        (Mtilde u).bind fun w => if hw : w.val < n then some ⟨w.val, hw⟩ else none
      else none)
    (fun u v w₀ hu hv => by
      by_cases huU : u ∈ I.U₂ <;> by_cases hvU : v ∈ I.U₂
      · simp only [huU, hvU, ↓reduceIte] at hu hv
        cases hMu : Mtilde u with
        | none => simp [hMu] at hu
        | some wu =>
          cases hMv : Mtilde v with
          | none => simp [hMv] at hv
          | some wv =>
            simp only [hMu, hMv, Option.bind_some] at hu hv
            split_ifs at hu hv with hwu hwv
            have hEq : (⟨wu.val, hwu⟩ : Fin n) = ⟨wv.val, hwv⟩ :=
              (Option.some.inj hu).trans (Option.some.inj hv).symm
            exact Mtilde.inj hMu (Fin.ext (by simpa using congrArg Fin.val hEq) ▸ hMv)
      · simp [hvU] at hv
      · simp [huU] at hu
      · simp [huU] at hu)

/-- Every stage-2 stable matching of `laToArrival I` contains every dummy pair `(ūᵢ, w̄ᵢ)`
(`main.tex:490`). -/
theorem stage2Stable_laToArrival_contains_bar {m n : ℕ} (I : TwoStageLAInstance m n)
    {Mtilde : PartialMatching m (n + (leavingMenList I).length)}
    (hM : (laToArrival I).IsStage2Stable Mtilde) (i : Fin (leavingMenList I).length) :
    Mtilde ((leavingMenList I)[i.val]) = some (Fin.natAdd n i) := by
  by_contra hne
  let u := (leavingMenList I)[i.val]
  let w := Fin.natAdd n i
  refine hM u w ⟨hne, ?_, ?_⟩
  · cases hMu : Mtilde u with
    | none => exact Or.inl rfl
    | some w' =>
      have hw'ne : w' ≠ w := fun heq => hne (hMu.trans (congrArg some heq))
      refine Or.inr ⟨w', rfl, ?_⟩
      rw [Fin.lt_def, laToArrival_menRank_dummy_top]
      have hnz : ((laToArrival I).prefs.menRank u w').val ≠ 0 := by
        intro hz
        have hEq : (laToArrival I).prefs.menRank u w' = (laToArrival I).prefs.menRank u w :=
          Fin.ext (hz.trans (laToArrival_menRank_dummy_top I i).symm)
        exact hw'ne ((laToArrival I).prefs.menRank_injective u hEq)
      exact Nat.pos_of_ne_zero hnz
  · cases hMw : Mtilde.symm w with
    | none => exact Or.inl rfl
    | some u' =>
      have hu'ne : u' ≠ u := fun heq => hne (Mtilde.eq_some_iff.1 (by rwa [heq] at hMw))
      refine Or.inr ⟨u', rfl, ?_⟩
      rw [Fin.lt_def, laToArrival_womenRank_dummy_top]
      have hnz : ((laToArrival I).prefs.womenRank w u').val ≠ 0 := by
        intro hz
        have hEq : (laToArrival I).prefs.womenRank w u' = (laToArrival I).prefs.womenRank w u :=
          Fin.ext (hz.trans (laToArrival_womenRank_dummy_top I i).symm)
        exact hu'ne ((laToArrival I).prefs.womenRank_injective w hEq)
      exact Nat.pos_of_ne_zero hnz

theorem unionBar_restrictLA {m n : ℕ} (I : TwoStageLAInstance m n)
    {Mtilde : PartialMatching m (n + (leavingMenList I).length)}
    (hM : (laToArrival I).IsStage2Stable Mtilde) :
    unionBar I (restrictLA I Mtilde) = Mtilde := by
  have hbar := stage2Stable_laToArrival_contains_bar I hM
  refine PEquiv.ext fun u => ?_
  by_cases hu : u ∈ I.U₂
  · rw [unionBar_apply_of_mem_U₂ I _ hu]
    simp only [restrictLA, PartialMatching.ofInjOn_apply, hu, ↓reduceIte]
    cases hMu : Mtilde u with
    | none => rfl
    | some w =>
      have hw : w.val < n := by
        by_contra hge
        let i : Fin (leavingMenList I).length := ⟨w.val - n, by omega⟩
        have hw_eq : w = Fin.natAdd n i := Fin.ext (by simp [i]; omega)
        have hu_eq : u = (leavingMenList I)[i.val] := Mtilde.inj (hw_eq ▸ hMu) (hbar i)
        have hmem : u ∈ leavingMenList I := hu_eq ▸ List.getElem_mem i.isLt
        exact (mem_leavingMenList_iff I u).1 hmem hu
      simp only [Option.bind_some, hw, ↓reduceDIte, Option.map_some, Option.some.injEq]
      exact Fin.ext rfl
  · have huL : u ∈ leavingMenList I := (mem_leavingMenList_iff I u).2 hu
    let i : Fin (leavingMenList I).length := ⟨(leavingMenList I).idxOf u,
      List.idxOf_lt_length_iff.2 huL⟩
    have hi_eq : (leavingMenList I)[i.val] = u := List.getElem_idxOf i.isLt
    rw [← hi_eq, unionBar_apply_leaving, hbar i]

theorem restrictLA_unionBar {m n : ℕ} (I : TwoStageLAInstance m n)
    {M₂ : PartialMatching m n} (hdom : ∀ u w, M₂ u = some w → u ∈ I.U₂) :
    restrictLA I (unionBar I M₂) = M₂ := by
  refine PEquiv.ext fun u => ?_
  by_cases hu : u ∈ I.U₂
  · simp only [restrictLA, PartialMatching.ofInjOn_apply, hu, ↓reduceIte,
      unionBar_apply_of_mem_U₂ I M₂ hu]
    cases hMu : M₂ u with
    | none => rfl
    | some w => simp [w.isLt]
  · simp only [restrictLA, PartialMatching.ofInjOn_apply, hu, ↓reduceIte]
    cases hMu : M₂ u with
    | none => rfl
    | some w => exact absurd (hdom u w hMu) hu

/-- **Lemma 5 (general `2-LA-SMP` form, `main.tex:486-495`)**: for any matching `M₂` supported on
`I.U₂`, `M₂` is stage-2 stable in `I` if and only if `M₂ ∪ M̄` (`unionBar I M₂`) is stage-2 stable
in `laToArrival I`. -/
theorem isStage2Stable_la_iff_unionBar {m n : ℕ} (I : TwoStageLAInstance m n)
    {M₂ : PartialMatching m n} (hdom : ∀ u w, M₂ u = some w → u ∈ I.U₂) :
    I.IsStage2Stable M₂ ↔ (laToArrival I).IsStage2Stable (unionBar I M₂) := by
  change (I.prefs.restrict I.U₂ Finset.univ).IsStable M₂ ↔ _
  rw [I.prefs.isStable_restrict_iff]
  constructor
  · rintro ⟨_, hnb⟩ u w ⟨hne, hpu, hwu⟩
    by_cases hw : w.val < n
    · let w₀ : Fin n := ⟨w.val, hw⟩
      have hw_eq : w = Fin.castAdd (leavingMenList I).length w₀ := Fin.ext rfl
      by_cases hu : u ∈ I.U₂
      · refine hnb u hu w₀ (Finset.mem_univ w₀) ⟨?_, ?_⟩
        · rw [unionBar_apply_of_mem_U₂ I M₂ hu] at hpu
          rcases hpu with hnone | ⟨w', hw', hlt⟩
          · exact Or.inl (by simpa using hnone)
          · rw [Option.map_eq_some_iff] at hw'
            obtain ⟨w₁, hw₁, rfl⟩ := hw'
            rw [hw_eq, laToArrival_menRank_castAdd_lt_iff] at hlt
            exact Or.inr ⟨w₁, hw₁, hlt⟩
        · cases hsym : (unionBar I M₂).symm w with
          | none =>
            have hM₂w : M₂.symm w₀ = none := by
              by_contra hne0
              obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hne0)
              have hu₁U : u₁ ∈ I.U₂ := hdom u₁ w₀ (M₂.eq_some_iff.1 hu₁)
              have hEq : unionBar I M₂ u₁ = some w := by
                rw [unionBar_apply_of_mem_U₂ I M₂ hu₁U, M₂.eq_some_iff.1 hu₁, Option.map_some,
                  hw_eq]
              have := (unionBar I M₂).eq_some_iff.2 hEq
              rw [hsym] at this; cases this
            exact Or.inl hM₂w
          | some u₁ =>
            have hbu₁ : unionBar I M₂ u₁ = some w := (unionBar I M₂).eq_some_iff.1 hsym
            have hu₁U : u₁ ∈ I.U₂ := by
              by_contra hnotU
              have hu₁L : u₁ ∈ leavingMenList I := (mem_leavingMenList_iff I u₁).2 hnotU
              let i : Fin (leavingMenList I).length :=
                ⟨(leavingMenList I).idxOf u₁, List.idxOf_lt_length_iff.2 hu₁L⟩
              have hi_eq : (leavingMenList I)[i.val] = u₁ := List.getElem_idxOf i.isLt
              have hbar : unionBar I M₂ u₁ = some (Fin.natAdd n i) :=
                hi_eq ▸ unionBar_apply_leaving I M₂ i
              have hval := congrArg Fin.val (Option.some.inj (hbu₁.symm.trans hbar))
              simp only [Fin.val_natAdd] at hval
              omega
            rw [unionBar_apply_of_mem_U₂ I M₂ hu₁U, Option.map_eq_some_iff] at hbu₁
            obtain ⟨w₁, hw₁, hw₁eq⟩ := hbu₁
            have hw₁w₀ : w₁ = w₀ := Fin.ext (by simpa [w₀] using congrArg Fin.val hw₁eq)
            have hM₂w : M₂.symm w₀ = some u₁ := M₂.eq_some_iff.2 (hw₁w₀ ▸ hw₁)
            rw [hsym] at hwu
            rcases hwu with hnone | ⟨u', hu', hlt⟩
            · cases hnone
            · have hu'eq : u' = u₁ := Option.some.inj hu'.symm
              rw [hu'eq, hw_eq, laToArrival_womenRank_castAdd, laToArrival_womenRank_castAdd] at hlt
              exact Or.inr ⟨u₁, hM₂w, hlt⟩
      · -- `u ∉ I.U₂` is matched to his rank-0 dummy woman `w̄ᵢ`!
        have huL : u ∈ leavingMenList I := (mem_leavingMenList_iff I u).2 hu
        let i : Fin (leavingMenList I).length :=
          ⟨(leavingMenList I).idxOf u, List.idxOf_lt_length_iff.2 huL⟩
        have hi_eq : (leavingMenList I)[i.val] = u := List.getElem_idxOf i.isLt
        have hbar : unionBar I M₂ u = some (Fin.natAdd n i) :=
          hi_eq ▸ unionBar_apply_leaving I M₂ i
        rcases hpu with hnone | ⟨w', hw', hlt⟩
        · simp [hbar] at hnone
        · have hw'eq : w' = Fin.natAdd n i := Option.some.inj (hw'.symm.trans hbar)
          rw [hw'eq, Fin.lt_def, ← hi_eq, laToArrival_menRank_dummy_top] at hlt
          exact Nat.not_lt_zero _ hlt
    · -- Dummy woman `w = Fin.natAdd n i` is matched to her rank-0 man `ūᵢ`!
      obtain ⟨i, rfl⟩ : ∃ i : Fin (leavingMenList I).length, w = Fin.natAdd n i :=
        ⟨⟨w.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
      have hsym : (unionBar I M₂).symm (Fin.natAdd n i) = some ((leavingMenList I)[i.val]) :=
        (unionBar I M₂).eq_some_iff.2 (unionBar_apply_leaving I M₂ i)
      rw [hsym] at hwu
      rcases hwu with hnone | ⟨u', hu', hlt⟩
      · cases hnone
      · have hu'eq : u' = (leavingMenList I)[i.val] := Option.some.inj hu'.symm
        rw [hu'eq, Fin.lt_def, laToArrival_womenRank_dummy_top] at hlt
        exact Nat.not_lt_zero _ hlt
  · intro hst
    refine ⟨fun u w h => ⟨hdom u w h, Finset.mem_univ w⟩, fun u hu w₀ _ ⟨hpu, hwu⟩ => ?_⟩
    let w := Fin.castAdd (leavingMenList I).length w₀
    have hpu' : unionBar I M₂ u = none ∨ ∃ w', unionBar I M₂ u = some w' ∧
        (laToArrival I).prefs.menRank u w < (laToArrival I).prefs.menRank u w' := by
      rw [unionBar_apply_of_mem_U₂ I M₂ hu]
      rcases hpu with hnone | ⟨w₁, hw₁, hlt⟩
      · exact Or.inl (by simp [hnone])
      · exact Or.inr ⟨Fin.castAdd _ w₁, by simp [hw₁],
          (laToArrival_menRank_castAdd_lt_iff I u w₀ w₁).2 hlt⟩
    have hwu' : (unionBar I M₂).symm w = none ∨ ∃ u', (unionBar I M₂).symm w = some u' ∧
        (laToArrival I).prefs.womenRank w u < (laToArrival I).prefs.womenRank w u' := by
      rcases hwu with hnone | ⟨u₁, hu₁, hlt⟩
      · left
        by_contra hne0
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 hne0)
        have hbu' : unionBar I M₂ u' = some w := (unionBar I M₂).eq_some_iff.1 hu'
        by_cases hu'U : u' ∈ I.U₂
        · rw [unionBar_apply_of_mem_U₂ I M₂ hu'U, Option.map_eq_some_iff] at hbu'
          obtain ⟨w₁, hw₁, hw₁eq⟩ := hbu'
          have hw₁w₀ : w₁ = w₀ := Fin.ext (by simpa [w] using congrArg Fin.val hw₁eq)
          have := M₂.eq_some_iff.2 (hw₁w₀ ▸ hw₁)
          rw [hnone] at this; cases this
        · have hu'L : u' ∈ leavingMenList I := (mem_leavingMenList_iff I u').2 hu'U
          let i : Fin (leavingMenList I).length :=
            ⟨(leavingMenList I).idxOf u', List.idxOf_lt_length_iff.2 hu'L⟩
          have hi_eq : (leavingMenList I)[i.val] = u' := List.getElem_idxOf i.isLt
          have hbar : unionBar I M₂ u' = some (Fin.natAdd n i) :=
            hi_eq ▸ unionBar_apply_leaving I M₂ i
          have hval := congrArg Fin.val (Option.some.inj (hbu'.symm.trans hbar))
          simp only [w, Fin.val_castAdd, Fin.val_natAdd] at hval
          have := w₀.isLt
          omega
      · have hu₁U : u₁ ∈ I.U₂ := hdom u₁ w₀ (M₂.eq_some_iff.1 hu₁)
        have hsym : (unionBar I M₂).symm w = some u₁ :=
          (unionBar I M₂).eq_some_iff.2 (by
            rw [unionBar_apply_of_mem_U₂ I M₂ hu₁U, M₂.eq_some_iff.1 hu₁, Option.map_some])
        exact Or.inr ⟨u₁, hsym, by
          rwa [laToArrival_womenRank_castAdd, laToArrival_womenRank_castAdd]⟩
    have hne : unionBar I M₂ u ≠ some w := by
      intro hEq
      rcases hpu' with hnone | ⟨w', hw', hlt⟩
      · simp [hEq] at hnone
      · exact lt_irrefl _ ((Option.some.inj (hw'.symm.trans hEq)) ▸ hlt)
    exact hst u w ⟨hne, hpu', hwu'⟩

/-- **Lemma 5 (`2-L-SMP` form, `main.tex:486-488`)**: for `J : TwoStageLeavingInstance m n` and
`M₂` supported on `J.U₂`, `M₂` is stage-2 stable in `J` iff `M₂ ∪ M̄` is stage-2 stable in
`laToArrival (TwoStageLAInstance.ofLeaving J)`. -/
theorem isStage2Stable_leaving_iff_unionBar {m n : ℕ} (J : TwoStageLeavingInstance m n)
    {M₂ : PartialMatching m n} (hdom : ∀ u w, M₂ u = some w → u ∈ J.U₂) :
    J.IsStage2Stable M₂ ↔
      (laToArrival (TwoStageLAInstance.ofLeaving J)).IsStage2Stable
        (unionBar (TwoStageLAInstance.ofLeaving J) M₂) :=
  isStage2Stable_la_iff_unionBar (TwoStageLAInstance.ofLeaving J) hdom

/-- Stage-1 stability correspondence between `I` and `laToArrival I`. -/
theorem isStage1Stable_la_iff_castWomen {m n : ℕ} (I : TwoStageLAInstance m n)
    (M₁ : PartialMatching m n) :
    I.IsStage1Stable M₁ ↔
      (laToArrival I).IsStage1Stable
        (castWomen (Nat.le_add_right n (leavingMenList I).length) M₁) := by
  let k := (leavingMenList I).length
  change (I.prefs.restrict Finset.univ I.W₁).IsStable M₁ ↔
    ((laToArrival I).prefs.restrict Finset.univ (I.W₁.map (Fin.castAddEmb k))).IsStable
      (castWomen (Nat.le_add_right n k) M₁)
  rw [I.prefs.isStable_restrict_iff, (laToArrival I).prefs.isStable_restrict_iff]
  constructor
  · rintro ⟨hdom, hnb⟩
    refine ⟨fun u w hw => ?_, fun u _ w hw ⟨hpu, hwu⟩ => ?_⟩
    · rw [castWomen_apply, Option.map_eq_some_iff] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      exact ⟨Finset.mem_univ u, Finset.mem_map.2 ⟨w₀, (hdom u w₀ hw₀).2, rfl⟩⟩
    · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_map.1 hw
      refine hnb u (Finset.mem_univ u) w₀ hw₀ ⟨?_, ?_⟩
      · rcases hpu with hnone | ⟨w', hw', hlt⟩
        · exact Or.inl (by simpa [castWomen_apply] using hnone)
        · rw [castWomen_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w₁, hw₁, rfl⟩ := hw'
          exact Or.inr ⟨w₁, hw₁, (laToArrival_menRank_castAdd_lt_iff I u w₀ w₁).1 hlt⟩
      · change (castWomen (Nat.le_add_right n k) M₁).symm (w₀.castLE (Nat.le_add_right n k)) =
          none ∨
          ∃ u', (castWomen (Nat.le_add_right n k) M₁).symm (w₀.castLE (Nat.le_add_right n k)) =
            some u' ∧
            (laToArrival I).prefs.womenRank (Fin.castAdd k w₀) u <
              (laToArrival I).prefs.womenRank (Fin.castAdd k w₀) u' at hwu
        rw [castWomen_symm_castLE] at hwu
        rcases hwu with hnone | ⟨u', hu', hlt⟩
        · exact Or.inl hnone
        · rw [laToArrival_womenRank_castAdd, laToArrival_womenRank_castAdd] at hlt
          exact Or.inr ⟨u', hu', hlt⟩
  · rintro ⟨hdom, hnb⟩
    refine ⟨fun u w hw => ?_, fun u _ w₀ hw₀ ⟨hpu, hwu⟩ => ?_⟩
    · have hcast : castWomen (Nat.le_add_right n k) M₁ u = some (Fin.castAdd k w) := by
        simp [castWomen_apply, hw, Fin.castAdd]
      obtain ⟨w₁, hw₁, hEq⟩ := Finset.mem_map.1 (hdom u _ hcast).2
      have hw₁w : w₁ = w := Fin.ext (by simpa using congrArg Fin.val hEq)
      exact ⟨Finset.mem_univ u, hw₁w ▸ hw₁⟩
    · refine hnb u (Finset.mem_univ u) (Fin.castAdd k w₀) (Finset.mem_map.2 ⟨w₀, hw₀, rfl⟩)
        ⟨?_, ?_⟩
      · rcases hpu with hnone | ⟨w₁, hw₁, hlt⟩
        · exact Or.inl (by simp [castWomen_apply, hnone])
        · exact Or.inr ⟨Fin.castAdd k w₁, by simp [castWomen_apply, hw₁, Fin.castAdd],
            (laToArrival_menRank_castAdd_lt_iff I u w₀ w₁).2 hlt⟩
      · change (castWomen (Nat.le_add_right n k) M₁).symm (w₀.castLE (Nat.le_add_right n k)) =
          none ∨
          ∃ u', (castWomen (Nat.le_add_right n k) M₁).symm (w₀.castLE (Nat.le_add_right n k)) =
            some u' ∧
            (laToArrival I).prefs.womenRank (Fin.castAdd k w₀) u <
              (laToArrival I).prefs.womenRank (Fin.castAdd k w₀) u'
        rw [castWomen_symm_castLE]
        rcases hwu with hnone | ⟨u', hu', hlt⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨u', hu', by
            rwa [laToArrival_womenRank_castAdd, laToArrival_womenRank_castAdd]⟩

/-- Exact divorce preservation under the reduction `M₂ ↦ M₂ ∪ M̄` (`main.tex:493`). -/
theorem divorceCount_unionBar {m n : ℕ} (I : TwoStageLAInstance m n)
    (M₁ : PartialMatching m n) {M₂ : PartialMatching m n}
    (hdom : ∀ u w, M₂ u = some w → u ∈ I.U₂) :
    divorceCount (castWomen (Nat.le_add_right n (leavingMenList I).length) M₁) (unionBar I M₂) =
      divorceCount M₁ M₂ := by
  rw [divorceCount_eq_card_divorcedMen, divorceCount_eq_card_divorcedMen]
  congr 1
  ext u
  simp only [mem_divorcedMen, castWomen_apply]
  by_cases hu : u ∈ I.U₂
  · rw [unionBar_apply_of_mem_U₂ I M₂ hu]
    cases h1 : M₁ u <;> cases h2 : M₂ u
    · simp
    · simp
    · simp
    · simp only [Option.isSome_some, Option.map_some, ne_eq, Option.some.injEq, true_and]
      exact not_congr ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h),
        fun h => Fin.ext (by simp [h])⟩
  · have hM₂u : M₂ u = none := by
      cases h : M₂ u with
      | none => rfl
      | some w => exact absurd (hdom u w h) hu
    have huL : u ∈ leavingMenList I := (mem_leavingMenList_iff I u).2 hu
    let i : Fin (leavingMenList I).length :=
      ⟨(leavingMenList I).idxOf u, List.idxOf_lt_length_iff.2 huL⟩
    have hi_eq : (leavingMenList I)[i.val] = u := List.getElem_idxOf i.isLt
    have hbar : unionBar I M₂ u = some (Fin.natAdd n i) :=
      hi_eq ▸ unionBar_apply_leaving I M₂ i
    rw [hbar, hM₂u]
    cases h1 : M₁ u with
    | none => simp
    | some w =>
      have hne : (w.castLE (Nat.le_add_right n (leavingMenList I).length)) ≠ Fin.natAdd n i := by
        intro hEq
        have hval := congrArg Fin.val hEq
        simp only [Fin.val_castLE, Fin.val_natAdd] at hval
        have := w.isLt
        omega
      simp [hne]

/-! ### Dominance Property and Theorem 2 for `2-LA-SMP` and `2-L-SMP` (`main.tex:495-499`) -/

/-- **Dominance Property for `2-LA-SMP`**: if `(M₁, M₂)` is stable for stages 1 and 2 and `M'₁`
men-dominates `M₁` at stage 1, there exists a stage-2 stable `M'₂` with
`|M'₁ \ M'₂| ≤ |M₁ \ M₂|`. -/
theorem dominance_property_la {m n : ℕ} (I : TwoStageLAInstance m n)
    {M₁ M₂ M'₁ : PartialMatching m n}
    (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) (hM'₁ : I.IsStage1Stable M'₁)
    (hdom : MenDominates I.stage1 M'₁ M₁) :
    ∃ M'₂ : PartialMatching m n,
      I.IsStage2Stable M'₂ ∧ divorceCount M'₁ M'₂ ≤ divorceCount M₁ M₂ := by
  let k := (leavingMenList I).length
  have hdom₂ : ∀ u w, M₂ u = some w → u ∈ I.U₂ := fun u w h =>
    (((I.prefs.isStable_restrict_iff M₂).1 hM₂).1 u w h).1
  have h1' := (isStage1Stable_la_iff_castWomen I M₁).1 hM₁
  have h1'' := (isStage1Stable_la_iff_castWomen I M'₁).1 hM'₁
  have h2' := (isStage2Stable_la_iff_unionBar I hdom₂).1 hM₂
  have hdom' : MenDominates (laToArrival I).stage1
      (castWomen (Nat.le_add_right n k) M'₁) (castWomen (Nat.le_add_right n k) M₁) := by
    change MenDominates ((laToArrival I).prefs.restrict Finset.univ (laToArrival I).W₁) _ _
    rw [menDominates_restrict_iff_toIncomplete (laToArrival I).prefs h1'' h1']
    have hdomI := (menDominates_restrict_iff_toIncomplete I.prefs hM'₁ hM₁).1 hdom
    intro u
    have hle := hdomI u
    simp only [castWomen_apply]
    cases ha : M'₁ u with
    | none =>
      cases hb : M₁ u with
      | none => exact le_rfl
      | some w =>
        rw [ha, hb, I.prefs.toIncomplete_propRank_none, I.prefs.toIncomplete_propRank_some] at hle
        exact absurd hle (not_le.2 (I.prefs.menRank u w).isLt)
    | some w' =>
      cases hb : M₁ u with
      | none => exact (laToArrival I).prefs.toIncomplete.propRank_le_propRank_none u _
      | some w =>
        rw [ha, hb, I.prefs.toIncomplete_propRank_some, I.prefs.toIncomplete_propRank_some] at hle
        change (laToArrival I).prefs.toIncomplete.propRank u (some (Fin.castAdd k w')) ≤
          (laToArrival I).prefs.toIncomplete.propRank u (some (Fin.castAdd k w))
        rw [(laToArrival I).prefs.toIncomplete_propRank_some,
          (laToArrival I).prefs.toIncomplete_propRank_some]
        exact not_lt.1 fun hlt => (not_lt.2 hle)
          ((laToArrival_menRank_castAdd_lt_iff I u w w').1 hlt)
  obtain ⟨Mtilde'₂, hMtilde'₂_st, hMtilde'₂_div⟩ :=
    dominance_property (laToArrival I) h1' h2' h1'' hdom'
  let M'₂ := restrictLA I Mtilde'₂
  have hdom'₂ : ∀ u w, M'₂ u = some w → u ∈ I.U₂ := by
    intro u w hw
    by_contra hnot
    simp [M'₂, restrictLA, hnot] at hw
  have hrecon : unionBar I M'₂ = Mtilde'₂ := unionBar_restrictLA I hMtilde'₂_st
  have hM'₂_st : I.IsStage2Stable M'₂ :=
    (isStage2Stable_la_iff_unionBar I hdom'₂).2 (hrecon.symm ▸ hMtilde'₂_st)
  refine ⟨M'₂, hM'₂_st, ?_⟩
  rw [← hrecon, divorceCount_unionBar I M'₁ hdom'₂, divorceCount_unionBar I M₁ hdom₂]
    at hMtilde'₂_div
  exact hMtilde'₂_div

/-- Stage 1 of `Opt-2-Stage` on `2-LA-SMP`: men-optimal stable matching on `(U₁, W₁)`. -/
@[expose] def opt2StageLAStage1 {m n : ℕ} (I : TwoStageLAInstance m n) : PartialMatching m n :=
  I.stage1.deferredAcceptance

/-- Stage 2 of `Opt-2-Stage` on `2-LA-SMP`: maximum-weight stable matching on `(U₂, W₂)` with
indicator weight `1` on stage-1 pairs. -/
def opt2StageLAStage2 {m n : ℕ} (I : TwoStageLAInstance m n) : PartialMatching m n :=
  maxWeightStableMatching I.stage2 (opt2StageWeight (opt2StageLAStage1 I))

theorem isStage1Stable_opt2StageLAStage1 {m n : ℕ} (I : TwoStageLAInstance m n) :
    I.IsStage1Stable (opt2StageLAStage1 I) :=
  I.stage1.isStable_deferredAcceptance

theorem isStage2Stable_opt2StageLAStage2 {m n : ℕ} (I : TwoStageLAInstance m n) :
    I.IsStage2Stable (opt2StageLAStage2 I) :=
  isStable_maxWeightStableMatching I.stage2 _

/-- **Theorem 2 (`2-LA-SMP`, `main.tex:497-499`)**: `Opt-2-Stage` outputs an optimal solution to
`2-LA-SMP`. -/
theorem opt2StageLA_isOptimal {m n : ℕ} (I : TwoStageLAInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) :
    divorceCount (opt2StageLAStage1 I) (opt2StageLAStage2 I) ≤ divorceCount M₁ M₂ := by
  have hdom : MenDominates I.stage1 (opt2StageLAStage1 I) M₁ :=
    I.stage1.propRank_deferredAcceptance_le_of_isStable hM₁
  obtain ⟨M'₂, hM'₂_st, hM'₂_div⟩ :=
    dominance_property_la I hM₁ hM₂ (isStage1Stable_opt2StageLAStage1 I) hdom
  have hw_le : matchingWeight (opt2StageWeight (opt2StageLAStage1 I)) M'₂ ≤
      matchingWeight (opt2StageWeight (opt2StageLAStage1 I)) (opt2StageLAStage2 I) :=
    matchingWeight_le_maxWeightStableMatching I.stage2
      (I.prefs.nodup_restrict_propPref I.U₂ Finset.univ)
      (I.prefs.nodup_restrict_recvPref I.U₂ Finset.univ)
      (opt2StageWeight (opt2StageLAStage1 I)) hM'₂_st
  rw [matchingWeight_opt2StageWeight, matchingWeight_opt2StageWeight] at hw_le
  have hopt : divorceCount (opt2StageLAStage1 I) (opt2StageLAStage2 I) ≤
      divorceCount (opt2StageLAStage1 I) M'₂ :=
    divorceCount_le_iff_card_sharedPairs_ge.2 (Int.ofNat_le.1 hw_le)
  exact hopt.trans hM'₂_div

/-- Stage 1 of `Opt-2-Stage` on `2-L-SMP`. -/
@[expose] def opt2StageLeavingStage1 {m n : ℕ} (J : TwoStageLeavingInstance m n) :
    PartialMatching m n :=
  J.prefs.menOptimal

/-- Stage 2 of `Opt-2-Stage` on `2-L-SMP`. -/
def opt2StageLeavingStage2 {m n : ℕ} (J : TwoStageLeavingInstance m n) : PartialMatching m n :=
  maxWeightStableMatching J.stage2 (opt2StageWeight (opt2StageLeavingStage1 J))

theorem isStage1Stable_opt2StageLeavingStage1 {m n : ℕ} (J : TwoStageLeavingInstance m n) :
    J.IsStage1Stable (opt2StageLeavingStage1 J) :=
  J.prefs.isStable_menOptimal

theorem isStage2Stable_opt2StageLeavingStage2 {m n : ℕ} (J : TwoStageLeavingInstance m n) :
    J.IsStage2Stable (opt2StageLeavingStage2 J) :=
  isStable_maxWeightStableMatching J.stage2 _

/-- **Theorem 2 (`2-L-SMP`, `main.tex:497-499`)**: `Opt-2-Stage` outputs an optimal solution to
`2-L-SMP`. -/
theorem opt2StageLeaving_isOptimal {m n : ℕ} (J : TwoStageLeavingInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : J.IsStage1Stable M₁) (hM₂ : J.IsStage2Stable M₂) :
    divorceCount (opt2StageLeavingStage1 J) (opt2StageLeavingStage2 J) ≤ divorceCount M₁ M₂ := by
  let I := TwoStageLAInstance.ofLeaving J
  have h1 : opt2StageLeavingStage1 J = opt2StageLAStage1 I := by
    simp only [opt2StageLeavingStage1, opt2StageLAStage1, I, TwoStageLAInstance.stage1_ofLeaving,
      J.stage1_deferredAcceptance_eq_menOptimal]
  have h2 : opt2StageLeavingStage2 J = opt2StageLAStage2 I := by
    simp [opt2StageLeavingStage2, opt2StageLAStage2, TwoStageLAInstance.stage2_ofLeaving, h1, I]
  rw [h1, h2]
  have hM₁' : I.IsStage1Stable M₁ := (TwoStageLAInstance.isStage1Stable_ofLeaving_iff J M₁).2 hM₁
  exact opt2StageLA_isOptimal I hM₁' hM₂

/-! ### Type-enforced online model and polynomial complexity bounds for `2-LA-SMP` -/

/-- A deterministic online algorithm for `2-LA-SMP` (`main.tex:251, 497-499`):
`stage1` sees only `CompleteInstance m n₁`, with no access to which men leave (`U₂ ⊆ Fin m`)
or which women arrive (`n₁..n₂ - 1`). -/
structure OnlineTwoStageLAAlg where
  /-- Stage-1 decision given only the `(m, n₁)` instance. -/
  stage1 : ∀ {m n₁ : ℕ}, CompleteInstance m n₁ → PartialMatching m n₁
  /-- Stage-2 decision given `n₁ ≤ n₂`, remaining men `U₂ ⊆ Fin m`, and the full `(m, n₂)`
  preferences. -/
  stage2 : ∀ {m n₁ n₂ : ℕ}, n₁ ≤ n₂ → Finset (Fin m) → CompleteInstance m n₂ →
    PartialMatching m n₂
  /-- Stage-1 output is always stable. -/
  stage1_stable : ∀ {m n₁ : ℕ} (I₁ : CompleteInstance m n₁), I₁.IsStable (stage1 I₁)
  /-- Stage-2 output is always stable on `(U₂, Fin n₂)`. -/
  stage2_stable : ∀ {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (U₂ : Finset (Fin m))
    (I₂ : CompleteInstance m n₂), (I₂.restrict U₂ Finset.univ).IsStable (stage2 h U₂ I₂)

/-- `Opt-2-Stage` packaged as a type-enforced `OnlineTwoStageLAAlg`. -/
def opt2StageLAOnlineAlg : OnlineTwoStageLAAlg where
  stage1 I₁ := I₁.menOptimal
  stage2 h U₂ I₂ :=
    maxWeightStableMatching (I₂.restrict U₂ Finset.univ)
      (opt2StageWeight (castWomen h (I₂.restrictWomen h).menOptimal))
  stage1_stable I₁ := I₁.isStable_menOptimal
  stage2_stable _ _ _ := isStable_maxWeightStableMatching _ _

/-- **Theorem 2 (type-enforced online form, `main.tex:497-499`)**: `opt2StageLAOnlineAlg` achieves
the optimal divorce count on every `2-LA-SMP` instance. -/
theorem opt2StageLAOnlineAlg_isOptimal {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (U₂ : Finset (Fin m)) (I₂ : CompleteInstance m n₂)
    {M₁ : PartialMatching m n₁} {M₂ : PartialMatching m n₂}
    (hM₁ : (I₂.restrictWomen h).IsStable M₁)
    (hM₂ : (I₂.restrict U₂ Finset.univ).IsStable M₂) :
    divorceCount (castWomen h (opt2StageLAOnlineAlg.stage1 (I₂.restrictWomen h)))
      (opt2StageLAOnlineAlg.stage2 h U₂ I₂) ≤
      divorceCount (castWomen h M₁) M₂ := by
  let I : TwoStageLAInstance m n₂ := ⟨I₂, U₂, prefixWomen h⟩
  have h1 : castWomen h (opt2StageLAOnlineAlg.stage1 (I₂.restrictWomen h)) =
      opt2StageLAStage1 I := by
    simpa [opt2StageLAOnlineAlg, opt2StageLAStage1, I, TwoStageLAInstance.stage1_mk] using
      castWomen_menOptimal_restrictWomen I₂ h
  have h2 : opt2StageLAOnlineAlg.stage2 h U₂ I₂ = opt2StageLAStage2 I := by
    simp only [opt2StageLAOnlineAlg, opt2StageLAStage2, I, TwoStageLAInstance.stage2_mk]
    rw [← h1]
    rfl
  rw [h1, h2]
  exact opt2StageLA_isOptimal I ((isStable_restrictWomen_iff I₂ h M₁).1 hM₁) hM₂

/-- Explicit polynomial complexity bounds for `Opt-2-Stage` on `2-LA-SMP`:
stage 1 takes at most `m * n` rejections and stage 2 runs Edmonds–Karp for at most
`(m * n + 2) ^ 3` augmentations. -/
theorem opt2StageLA_complexity_le {m n : ℕ} (I : TwoStageLAInstance m n) :
    (∑ u : Fin m, I.stage1.finalState u) ≤ m * n ∧
    (edmondsKarpDense (picardNetwork I.stage2
      (opt2StageWeight (opt2StageLAStage1 I)))).augmentations ≤ (m * n + 2) ^ 3 := by
  refine ⟨?_, maxWeightStableMatching_augmentations_le I.stage2
    (I.prefs.nodup_restrict_propPref I.U₂ Finset.univ) _⟩
  have h1 := I.stage1.sum_finalState_le
  have htot : I.stage1.totalLength ≤ m * n := by
    unfold IncompleteInstance.totalLength
    calc ∑ u : Fin m, (I.stage1.propPref u).length
        ≤ ∑ _u : Fin m, n := Finset.sum_le_sum fun u _ => by
          have hnd : (I.stage1.propPref u).Nodup :=
            I.prefs.nodup_restrict_propPref Finset.univ I.W₁ u
          rw [← List.toFinset_card_of_nodup hnd]
          simpa using Finset.card_le_univ (I.stage1.propPref u).toFinset
      _ = m * n := by simp
  exact h1.trans htot

/-! ### Concrete non-vacuity witness for `2-LA-SMP` (with both a leaving man and arriving woman) -/

private def laWitnessInstance : TwoStageLAInstance 3 3 where
  prefs :=
    { menPref := fun _ => 1
      womenPref := fun _ => 1 }
  U₂ := {0, 2}
  W₁ := {0, 1}

/-- Concrete `3 × 3` non-vacuity witness for Theorem 2 (`2-LA-SMP`) where man `1` leaves
(`U₂ = {0, 2}`) and woman `2` arrives (`W₁ = {0, 1}`): `Opt-2-Stage` preserves `(0, 0)` and
incurs exactly `1` divorce (from leaving man `1`). -/
theorem opt2StageLA_nonvacuity_witness :
    ∃ (I : TwoStageLAInstance 3 3),
      I.U₂ ≠ Finset.univ ∧ I.W₁ ≠ Finset.univ ∧
      I.IsStage1Stable (opt2StageLAStage1 I) ∧
      I.IsStage2Stable (opt2StageLAStage2 I) ∧
      divorceCount (opt2StageLAStage1 I) (opt2StageLAStage2 I) = 1 := by
  let M₁ : PartialMatching 3 3 :=
    PartialMatching.ofInjOn (fun u => if u = 0 then some 0 else if u = 1 then some 1 else none)
      (fun u v w hu hv => by
        by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
        · exact hu0.trans hv0.symm
        · by_cases hv1 : v = 1 <;> simp [hu0, hv0, hv1] at hu hv
          exact absurd (hu.trans hv.symm) (by decide)
        · by_cases hu1 : u = 1 <;> simp [hu0, hv0, hu1] at hu hv
          exact absurd (hu.trans hv.symm) (by decide)
        · by_cases hu1 : u = 1 <;> by_cases hv1 : v = 1 <;> simp [hu0, hv0, hu1, hv1] at hu hv
          exact hu1.trans hv1.symm)
  let M₂ : PartialMatching 3 3 :=
    PartialMatching.ofInjOn (fun u => if u = 0 then some 0 else if u = 2 then some 1 else none)
      (fun u v w hu hv => by
        by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
        · exact hu0.trans hv0.symm
        · by_cases hv2 : v = 2 <;> simp [hu0, hv0, hv2] at hu hv
          exact absurd (hu.trans hv.symm) (by decide)
        · by_cases hu2 : u = 2 <;> simp [hu0, hv0, hu2] at hu hv
          exact absurd (hu.trans hv.symm) (by decide)
        · by_cases hu2 : u = 2 <;> by_cases hv2 : v = 2 <;> simp [hu0, hv0, hu2, hv2] at hu hv
          exact hu2.trans hv2.symm)
  have hM₁ : laWitnessInstance.IsStage1Stable M₁ := by
    rw [TwoStageLAInstance.isStage1Stable_iff]; decide
  have hM₂ : laWitnessInstance.IsStage2Stable M₂ := by
    rw [TwoStageLAInstance.isStage2Stable_iff]; decide
  have hopt_le : divorceCount (opt2StageLAStage1 laWitnessInstance)
      (opt2StageLAStage2 laWitnessInstance) ≤ 1 := by
    have hle := opt2StageLA_isOptimal laWitnessInstance hM₁ hM₂
    have hdiv : divorceCount M₁ M₂ = 1 := by decide
    omega
  have hopt_ge : 1 ≤ divorceCount (opt2StageLAStage1 laWitnessInstance)
      (opt2StageLAStage2 laWitnessInstance) := by
    rw [divorceCount_eq_card_divorcedMen]
    have h1_mem : (1 : Fin 3) ∈ divorcedMen (opt2StageLAStage1 laWitnessInstance)
        (opt2StageLAStage2 laWitnessInstance) := by
      rw [mem_divorcedMen]
      have hsame := laWitnessInstance.stage1.matchedProposers_eq_of_isStable
        (isStage1Stable_opt2StageLAStage1 laWitnessInstance) hM₁
      have h1_s1 : (opt2StageLAStage1 laWitnessInstance 1).isSome := by
        have hmem : (1 : Fin 3) ∈ PartialMatching.matchedProposers M₁ := by decide
        rw [← hsame, PartialMatching.mem_matchedProposers] at hmem
        exact hmem
      have h1_s2 : opt2StageLAStage2 laWitnessInstance 1 = none := by
        cases h : opt2StageLAStage2 laWitnessInstance 1 with
        | none => rfl
        | some w =>
          have hdom := (((laWitnessInstance.prefs.isStable_restrict_iff _).1
            (isStage2Stable_opt2StageLAStage2 laWitnessInstance)).1 1 w h).1
          exact absurd hdom (by decide)
      exact ⟨h1_s1, by rw [h1_s2]; exact Option.isSome_iff_ne_none.1 h1_s1⟩
    exact Finset.card_pos.2 ⟨1, h1_mem⟩
  exact ⟨laWitnessInstance, by decide, by decide,
    isStage1Stable_opt2StageLAStage1 laWitnessInstance,
    isStage2Stable_opt2StageLAStage2 laWitnessInstance, by omega⟩

end Papers.arxiv_2207_02057
