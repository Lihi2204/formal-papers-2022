module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2205_09686.MotzkinWords

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Motzkin Ballot Paths, Reversal, Generating Function, and $P_r / P_s$ Decomposition

Formalizes the Motzkin ballot path results from Section 3 of Archer–Graves:
- small and boundary evaluations of `motzkinBallot` ($T_{n,k}$),
- the reversal involution `reverseMotzkinBallotEquiv` on $\mathcal{T}_{n,k}$,
- the first-return decomposition `motzkinBallotEquivSucc`, recurrence `motzkinBallot_succ_succ`,
  and generating function identity `motzkinBallotSeries_eq` (`lemGFt`),
- the maximal-Motzkin-subpath split `prPsEquiv` (`PrPs`) and concrete check `exBreakM`.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:419–422` (`Lemma \ref{lemGFt}`): `motzkinBallotSeries_eq`.
- `main.tex:439–450` (`Definition \ref{PrPs}`, `Example \ref{exBreakM}`): `prPsEquiv`,
  `exBreakM`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### List-path bridges and prefix-height helpers -/

private def listDelta (w : List Combinatorics.MotzkinStep) : ℤ :=
  (w.count .up : ℤ) - (w.count .down : ℤ)

private lemma listDelta_singleton (s : Combinatorics.MotzkinStep) : listDelta [s] = s.delta := by
  cases s <;> simp [listDelta, Combinatorics.MotzkinStep.delta_up,
    Combinatorics.MotzkinStep.delta_level, Combinatorics.MotzkinStep.delta_down]

private lemma listDelta_append (w₁ w₂ : List Combinatorics.MotzkinStep) :
    listDelta (w₁ ++ w₂) = listDelta w₁ + listDelta w₂ := by
  simp only [listDelta, List.count_append, Nat.cast_add]; omega

private def prefixHeight (w : List Combinatorics.MotzkinStep) (i : ℕ) : ℤ :=
  listDelta (w.take i)

private lemma prefixHeight_length (w : List Combinatorics.MotzkinStep) :
    prefixHeight w w.length = listDelta w := by simp [prefixHeight]

private lemma take_succ_eq_append {α : Type*} :
    ∀ (w : List α) (i : ℕ) (_ : i < w.length), w.take (i + 1) = w.take i ++ [w[i]]
  | _ :: _, 0, _ => by simp
  | _ :: as, i + 1, hi => by
    rw [List.take_succ_cons, take_succ_eq_append as i (by simp at hi; omega)]
    simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]

private lemma prefixHeight_succ {w : List Combinatorics.MotzkinStep} {i : ℕ}
    (hi : i < w.length) : prefixHeight w (i + 1) = prefixHeight w i + w[i].delta := by
  simp only [prefixHeight, take_succ_eq_append w i hi, listDelta_append, listDelta_singleton]

private lemma prefixHeight_append_left {w₁ w₂ : List Combinatorics.MotzkinStep} {i : ℕ}
    (hi : i ≤ w₁.length) : prefixHeight (w₁ ++ w₂) i = prefixHeight w₁ i := by
  simp [prefixHeight, List.take_append_of_le_length hi]

private lemma prefixHeight_append_right (w₁ w₂ : List Combinatorics.MotzkinStep) (j : ℕ) :
    prefixHeight (w₁ ++ w₂) (w₁.length + j) = listDelta w₁ + prefixHeight w₂ j := by
  simp [prefixHeight, List.take_add, listDelta_append]

private lemma isMotzkinStepList_iff_delta (w : List Combinatorics.MotzkinStep) :
    IsMotzkinStepList w ↔ (∀ i ≤ w.length, 0 ≤ prefixHeight w i) ∧ listDelta w = 0 := by
  rw [isMotzkinStepList_iff]
  simp only [prefixHeight, listDelta]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i hi ↦ ?_, by omega⟩ <;>
    have := h1 i hi <;> omega

private lemma listDelta_eq_zero_of_all_level {w : List Combinatorics.MotzkinStep}
    (hall : ∀ c ∈ w, c = .level) : listDelta w = 0 := by
  have hu : w.count .up = 0 := List.count_eq_zero.mpr fun h ↦ by cases hall .up h
  have hd : w.count .down = 0 := List.count_eq_zero.mpr fun h ↦ by cases hall .down h
  simp [listDelta, hu, hd]

private lemma isMotzkinStepList_of_no_down_delta_zero {w : List Combinatorics.MotzkinStep}
    (hno : ∀ c ∈ w, c ≠ .down) (hzero : listDelta w = 0) : ∀ c ∈ w, c = .level := by
  have hdown : w.count .down = 0 := List.count_eq_zero.mpr fun hm ↦ hno .down hm rfl
  have hup : w.count .up = 0 := by
    simp only [listDelta, hdown, Nat.cast_zero, sub_zero] at hzero
    exact Int.ofNat.inj hzero
  intro c hc
  cases c with
  | up => exact absurd hc (List.count_eq_zero.mp hup)
  | level => rfl
  | down => exact absurd rfl (hno .down hc)

private lemma isMotzkinStepList_ofFn_step {n : ℕ} (P : Combinatorics.MotzkinPath n 0 0) :
    IsMotzkinStepList (List.ofFn P.step) := by
  rw [← motzkinListEquivMotzkinPath_symm_apply_toList n P]
  exact ((motzkinListEquivMotzkinPath n).symm P).2.2

private lemma all_level_of_motzkin_no_down {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0)
    (hno : ∀ i : Fin n, ω.step i ≠ .down) : ∀ i : Fin n, ω.step i = .level := by
  have hz := ((isMotzkinStepList_iff_delta (List.ofFn ω.step)).mp
    (isMotzkinStepList_ofFn_step ω)).2
  have hall := isMotzkinStepList_of_no_down_delta_zero (fun c hc ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [List.getElem_ofFn]; exact hno _) hz
  exact fun i ↦ hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private lemma isMotzkinBallot_motzkinListEquivMotzkinPath_iff {n k : ℕ} (w : MotzkinListWord n) :
    IsMotzkinBallot n k (motzkinListEquivMotzkinPath n w) ↔ IsMotzkinBallotList n k w.1 := by
  rw [isMotzkinBallot_iff, isMotzkinBallotList_iff]
  refine and_congr_right fun _ ↦ or_congr
    (and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h j ↦ ?_⟩)
    (and_congr_right fun hkn ↦ and_congr ?_ ?_)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    simpa [step_motzkinListEquivMotzkinPath] using h ⟨i, by rwa [← w.2.1]⟩
  · rw [step_motzkinListEquivMotzkinPath]; exact h _ (List.getElem_mem _)
  · refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · have hj' : j < w.1.length := by rw [w.2.1]; omega
      rw [List.getElem?_eq_getElem hj']; intro heq
      exact h ⟨j, by omega⟩ hj
        (by rw [step_motzkinListEquivMotzkinPath]; exact Option.some.inj heq)
    · rw [step_motzkinListEquivMotzkinPath]; intro heq
      have hj' : j.1 < w.1.length := by rw [w.2.1]; exact j.isLt
      exact h j.1 hj (by rw [List.getElem?_eq_getElem hj', heq])
  · have hlt : k - 1 < n := by omega
    have hlt' : k - 1 < w.1.length := by rw [w.2.1]; exact hlt
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq]
    exact ⟨fun ⟨_, heq⟩ ↦ by rwa [step_motzkinListEquivMotzkinPath] at heq,
      fun heq ↦ ⟨hlt, by rw [step_motzkinListEquivMotzkinPath]; exact heq⟩⟩

private lemma isMotzkinBallotList_ofFn_iff {n k : ℕ} (P : Combinatorics.MotzkinPath n 0 0) :
    IsMotzkinBallotList n k (List.ofFn P.step) ↔ IsMotzkinBallot n k P := by
  simpa [Equiv.apply_symm_apply] using (isMotzkinBallot_motzkinListEquivMotzkinPath_iff (k := k)
    ((motzkinListEquivMotzkinPath n).symm P)).symm

private def motzkinBallotPathEquivList (n k : ℕ) :
    MotzkinBallotPath n k ≃ { M : MotzkinListWord n // IsMotzkinBallotList n k M.1 } :=
  ((motzkinListEquivMotzkinPath n).subtypeEquiv
    (fun w ↦ (isMotzkinBallot_motzkinListEquivMotzkinPath_iff w).symm)).symm

private lemma motzkinBallotPathEquivList_apply_val {n k : ℕ} (P : MotzkinBallotPath n k) :
    ((motzkinBallotPathEquivList n k P).1).1 = List.ofFn P.1.step := by
  unfold motzkinBallotPathEquivList; exact motzkinListEquivMotzkinPath_symm_apply_toList n P.1

private lemma motzkinBallotPathEquivList_symm_step {n k : ℕ}
    (M : { M : MotzkinListWord n // IsMotzkinBallotList n k M.1 }) (i : Fin n) :
    (((motzkinBallotPathEquivList n k).symm M).1).step i =
      M.1.1[i.1]'(by rw [M.1.2.1]; exact i.isLt) := by
  unfold motzkinBallotPathEquivList; exact step_motzkinListEquivMotzkinPath n M.1 i

private def ofBallotList {n k : ℕ} (w : List Combinatorics.MotzkinStep)
    (hw : w.length = n) (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList n k w) :
    MotzkinBallotPath n k :=
  (motzkinBallotPathEquivList n k).symm ⟨⟨w, hw, hm⟩, hb⟩

private lemma list_ofFn_ofBallotList {n k : ℕ} (w : List Combinatorics.MotzkinStep)
    (hw : w.length = n) (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList n k w) :
    List.ofFn (ofBallotList w hw hm hb).1.step = w := by
  unfold ofBallotList
  exact List.ext_getElem (by simp [hw]) fun j _ _ ↦ by simp [motzkinBallotPathEquivList_symm_step]

private lemma ofBallotList_eq_iff {n k : ℕ} {w : List Combinatorics.MotzkinStep}
    (hw : w.length = n) (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList n k w)
    (P : MotzkinBallotPath n k) : ofBallotList w hw hm hb = P ↔ w = List.ofFn P.1.step := by
  refine ⟨by rintro rfl; exact (list_ofFn_ofBallotList w hw hm hb).symm, fun heq ↦ ?_⟩
  subst heq; apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext i
  unfold ofBallotList; rw [motzkinBallotPathEquivList_symm_step]; simp

/-! ### Boundary values and reversal on Motzkin ballot paths -/

/-- No Motzkin ballot path exists when `k = 0`. -/
theorem motzkinBallot_zero_eq_zero (n : ℕ) : motzkinBallot n 0 = 0 := by
  rw [motzkinBallot_def, Fintype.card_eq_zero_iff]
  exact ⟨fun P ↦ by have := (isMotzkinBallot_iff n 0 P.1).mp P.2; omega⟩

/-- No Motzkin ballot path of length `n < k - 1` exists for `1 ≤ k`. -/
theorem motzkinBallot_zero_of_lt {n k : ℕ} (hk : 1 ≤ k) (hlt : n < k - 1) :
    motzkinBallot n k = 0 := by
  rw [motzkinBallot_def, Fintype.card_eq_zero_iff]
  exact ⟨fun P ↦ by
    rcases ((isMotzkinBallot_iff n k P.1).mp P.2).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

/-- No Motzkin ballot path of length `0` exists for `2 ≤ k`. -/
theorem motzkinBallot_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) : motzkinBallot 0 k = 0 :=
  motzkinBallot_zero_of_lt (by omega) (by omega)

/-- For `1 ≤ k`, the unique element of $\mathcal{T}_{k-1,k}$ is the all-horizontal path. -/
theorem motzkinBallot_pred {k : ℕ} (hk : 1 ≤ k) : motzkinBallot (k - 1) k = 1 := by
  rw [motzkinBallot_def, Fintype.card_congr (motzkinBallotPathEquivList (k - 1) k),
    Fintype.card_eq_one_iff]
  let w0 : List Combinatorics.MotzkinStep := List.replicate (k - 1) .level
  have hw0_m : IsMotzkinStepList w0 := (isMotzkinStepList_iff w0).mpr
    ⟨fun i _ ↦ by rw [List.take_replicate]; simp [List.count_replicate],
      by simp [w0, List.count_replicate]⟩
  have hw0_b : IsMotzkinBallotList (k - 1) k w0 := (isMotzkinBallotList_iff (k - 1) k w0).mpr
    ⟨hk, Or.inl ⟨rfl, fun _ hc ↦ List.eq_of_mem_replicate hc⟩⟩
  refine ⟨⟨⟨w0, List.length_replicate, hw0_m⟩, hw0_b⟩, fun M ↦ ?_⟩
  ext1; ext1
  rcases ((isMotzkinBallotList_iff (k - 1) k M.1.1).mp M.2).2 with ⟨_, hall⟩ | ⟨_, _⟩
  · refine List.ext_getElem (by rw [M.1.2.1, List.length_replicate]) fun i _ _ ↦ ?_
    rw [List.getElem_replicate]; exact hall _ (List.getElem_mem _)
  · omega

/-- For `k = 1`, $T_{n,1} = 1$ if $n = 0$ and $0$ otherwise. -/
theorem motzkinBallot_one (n : ℕ) : motzkinBallot n 1 = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simpa using motzkinBallot_pred (k := 1) le_rfl
  · rw [motzkinBallot_def, Fintype.card_eq_zero_iff]; refine ⟨fun P ↦ ?_⟩
    rcases ((isMotzkinBallot_iff n 1 P.1).mp P.2).2 with ⟨_, _⟩ | ⟨_, _, hlt, hdown⟩
    · omega
    · have h0 := P.1.nextHeight?_height_castSucc ⟨0, by omega⟩
      rw [show (⟨0, by omega⟩ : Fin n).castSucc = 0 from Fin.ext rfl, P.1.height_zero] at h0
      simp only [Nat.sub_self] at hdown
      rw [show (⟨0, by omega⟩ : Fin n) = ⟨0, hlt⟩ from rfl, hdown,
        Combinatorics.MotzkinStep.nextHeight?_down_zero] at h0
      cases h0

/-- Reverse-ballot condition on a list of Motzkin steps: either `n = k - 1` and all steps are
`.level`, or `k ≤ n` and the last `.up` occurs at 0-indexed position `n - k`. -/
def IsReverseMotzkinBallotList (n k : ℕ) (w : List Combinatorics.MotzkinStep) : Prop :=
  1 ≤ k ∧ ((n = k - 1 ∧ ∀ c ∈ w, c = .level) ∨
    (k ≤ n ∧ w[n - k]? = some .up ∧ ∀ j : Fin n, n - k < j.1 → w[j.1]? ≠ some .up))

/-- Characterization of `IsReverseMotzkinBallotList` with unbounded `j : ℕ` when
`w.length = n`. -/
theorem isReverseMotzkinBallotList_iff (n k : ℕ) (w : List Combinatorics.MotzkinStep)
    (hw : w.length = n) :
    IsReverseMotzkinBallotList n k w ↔
      1 ≤ k ∧ ((n = k - 1 ∧ ∀ c ∈ w, c = .level) ∨
        (k ≤ n ∧ w[n - k]? = some .up ∧ ∀ j : ℕ, n - k < j → w[j]? ≠ some .up)) := by
  unfold IsReverseMotzkinBallotList
  refine and_congr_right fun _ ↦ or_congr_right <| and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j.1 hj⟩
  by_cases hjn : j < n
  · exact h ⟨j, hjn⟩ hj
  · rw [List.getElem?_eq_none (by omega)]; simp

instance instDecidablePredIsReverseMotzkinBallotList (n k : ℕ) :
    DecidablePred (IsReverseMotzkinBallotList n k) := fun w ↦
  inferInstanceAs (Decidable (1 ≤ k ∧ ((n = k - 1 ∧ ∀ c ∈ w, c = .level) ∨
    (k ≤ n ∧ w[n - k]? = some .up ∧ ∀ j : Fin n, n - k < j.1 → w[j.1]? ≠ some .up))))

private lemma getElem?_reverseMotzkinList {w : List Combinatorics.MotzkinStep} {i : ℕ}
    (hi : i < w.length) :
    (reverseMotzkinList w)[i]? =
      (w[w.length - 1 - i]?).map Combinatorics.MotzkinStep.reverse := by
  rw [reverseMotzkinList_def, List.getElem?_map, List.getElem?_reverse hi]

/-- Reversal carries `IsMotzkinBallotList n k` onto `IsReverseMotzkinBallotList n k`. -/
theorem isReverseMotzkinBallotList_reverseMotzkinList_iff {n k : ℕ}
    {w : List Combinatorics.MotzkinStep} (hw : w.length = n) :
    IsReverseMotzkinBallotList n k (reverseMotzkinList w) ↔ IsMotzkinBallotList n k w := by
  rw [isReverseMotzkinBallotList_iff n k (reverseMotzkinList w) (by simp [hw]),
    isMotzkinBallotList_iff]
  refine and_congr_right fun hk ↦ or_congr (and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_,
    fun h c hc ↦ ?_⟩) (and_congr_right fun hkn ↦ ?_)
  · have heq := h c.reverse (by
      rw [reverseMotzkinList_def]; exact List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)
    cases c <;> simp_all [Combinatorics.MotzkinStep.reverse_up,
      Combinatorics.MotzkinStep.reverse_level, Combinatorics.MotzkinStep.reverse_down]
  · rw [reverseMotzkinList_def] at hc; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    rw [h c' (List.mem_reverse.mp hc'), Combinatorics.MotzkinStep.reverse_level]
  · have hlast : (reverseMotzkinList w)[n - k]? = some .up ↔ w[k - 1]? = some .down := by
      rw [getElem?_reverseMotzkinList (by omega), show w.length - 1 - (n - k) = k - 1 by omega,
        List.getElem?_eq_getElem (by omega)]
      cases w[k - 1] <;> simp [Combinatorics.MotzkinStep.reverse_up,
        Combinatorics.MotzkinStep.reverse_level, Combinatorics.MotzkinStep.reverse_down]
    have hpre : (∀ j : ℕ, n - k < j → (reverseMotzkinList w)[j]? ≠ some .up) ↔
        (∀ j < k - 1, w[j]? ≠ some .down) := by
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have h1 := h (n - 1 - j) (by omega)
        rw [getElem?_reverseMotzkinList (by omega), show w.length - 1 - (n - 1 - j) = j by omega,
          List.getElem?_eq_getElem (by omega)] at h1
        rw [List.getElem?_eq_getElem (by omega)]
        exact fun hd ↦ h1 (by rw [Option.some.inj hd, Option.map_some,
          Combinatorics.MotzkinStep.reverse_down])
      · by_cases hjn : j < n
        · have h1 := h (w.length - 1 - j) (by omega)
          rw [getElem?_reverseMotzkinList (by omega), List.getElem?_eq_getElem (by omega)]
          rw [List.getElem?_eq_getElem (by omega)] at h1
          intro hup; apply h1
          cases hs : w[w.length - 1 - j] <;> rw [hs] at hup <;>
            simp [Combinatorics.MotzkinStep.reverse_up,
              Combinatorics.MotzkinStep.reverse_level] at hup ⊢
        · rw [List.getElem?_eq_none (by simp [hw]; omega)]; simp
    exact ⟨fun ⟨hl, hp⟩ ↦ ⟨hpre.mp hp, hlast.mp hl⟩,
      fun ⟨hp, hl⟩ ↦ ⟨hlast.mpr hl, hpre.mpr hp⟩⟩

/-- Reversal bijection $M \mapsto M^R$ between Motzkin ballot paths $\mathcal{T}_{n,k}$ and
Motzkin words whose last `.up` occurs at 0-indexed position `n - k` (or all `.level` when
`n = k - 1`). -/
def reverseMotzkinBallotEquiv (n k : ℕ) (_hk : 1 ≤ k) :
    MotzkinBallotPath n k ≃
      { M : MotzkinListWord n // IsReverseMotzkinBallotList n k M.1 } :=
  (motzkinBallotPathEquivList n k).trans
    ((reverseMotzkinWordEquiv n).subtypeEquiv fun M ↦ by
      rw [reverseMotzkinWordEquiv_apply, isReverseMotzkinBallotList_reverseMotzkinList_iff M.2.1])

@[simp] theorem reverseMotzkinBallotEquiv_apply_val (n k : ℕ) (hk : 1 ≤ k)
    (P : MotzkinBallotPath n k) :
    ((reverseMotzkinBallotEquiv n k hk P).1).1 = reverseMotzkinList (List.ofFn P.1.step) := by
  unfold reverseMotzkinBallotEquiv; simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  rw [reverseMotzkinWordEquiv_apply, motzkinBallotPathEquivList_apply_val]

@[simp] theorem reverseMotzkinBallotEquiv_symm_apply_step (n k : ℕ) (hk : 1 ≤ k)
    (M : { M : MotzkinListWord n // IsReverseMotzkinBallotList n k M.1 }) (i : Fin n) :
    (((reverseMotzkinBallotEquiv n k hk).symm M).1).step i =
      (reverseMotzkinList M.1.1)[i.1]'(by simp [M.1.2.1]) := by
  unfold reverseMotzkinBallotEquiv; simp only [Equiv.symm_trans_apply, Equiv.subtypeEquiv_symm]
  rw [motzkinBallotPathEquivList_symm_step]
  simp only [Equiv.subtypeEquiv_apply, reverseMotzkinWordEquiv_symm_apply]

/-! ### First-return recurrence and generating function (`lemGFt`) -/

private lemma nextHeight?_level_zero_inj {m : ℕ}
    (hs : Combinatorics.MotzkinStep.nextHeight? 0 .level = some m) : 0 = m :=
  Option.some.inj (by simpa using hs)

private lemma isMotzkinBallot_cons_level_iff {n k m : ℕ} (hk : 1 ≤ k)
    (hs : Combinatorics.MotzkinStep.nextHeight? 0 .level = some m)
    (tail : Combinatorics.MotzkinPath n m 0) :
    IsMotzkinBallot (n + 1) (k + 1) (Combinatorics.MotzkinPath.cons .level hs tail) ↔
      IsMotzkinBallot n k (tail.castHeight (nextHeight?_level_zero_inj hs).symm rfl) := by
  obtain rfl : m = 0 := (nextHeight?_level_zero_inj hs).symm
  rw [Combinatorics.MotzkinPath.castHeight_rfl, isMotzkinBallot_iff, isMotzkinBallot_iff]
  refine ⟨fun h ↦ ⟨hk, ?_⟩, fun h ↦ ⟨by omega, ?_⟩⟩
  · rcases h.2 with ⟨_, hall⟩ | ⟨_, hlt, _, hdown⟩
    · exact Or.inl ⟨by omega, fun j ↦ by simpa using hall j.succ⟩
    · refine Or.inr ⟨by omega, fun j hj ↦ hlt j.succ (by simp only [Fin.val_succ]; omega),
        ⟨by omega, ?_⟩⟩
      rw [show (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨k - 1, by omega⟩ : Fin n).succ from
        Fin.ext (by simp; omega), Combinatorics.MotzkinPath.step_cons_succ] at hdown; exact hdown
  · rcases h.2 with ⟨_, hall⟩ | ⟨_, hlt, hkn, hdown⟩
    · exact Or.inl ⟨by omega, Fin.cases (by simp) (fun j' ↦ by simpa using hall j')⟩
    · refine Or.inr ⟨by omega, Fin.cases (by simp) (fun j' hjs ↦
        hlt j' (by simp only [Fin.val_succ] at hjs; omega)), ⟨by omega, ?_⟩⟩
      rw [show (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨k - 1, hkn⟩ : Fin n).succ from
        Fin.ext (by simp; omega), Combinatorics.MotzkinPath.step_cons_succ]; exact hdown

private lemma isMotzkinBallot_elevate_append_iff {n k : ℕ} (hk : 1 ≤ k)
    (m : Fin n) (ω₁ : Combinatorics.MotzkinPath m.1 0 0)
    (ω₂ : Combinatorics.MotzkinPath (n - 1 - m.1) 0 0) :
    IsMotzkinBallot (n + 1) (k + 1)
        ((ω₁.elevate.append ω₂).cast (by have := m.isLt; omega)) ↔
      IsMotzkinBallot m.1 k ω₁ := by
  have hm := m.isLt
  have hlen : m.1 + 2 + (n - 1 - m.1) = n + 1 := by omega
  let ω : Combinatorics.MotzkinPath (n + 1) 0 0 := (ω₁.elevate.append ω₂).cast hlen
  have hstep0 : ω.step 0 = .up := by
    dsimp [ω]; rw [Combinatorics.MotzkinPath.step_cast,
      show Fin.cast hlen.symm 0 = Fin.castAdd (n - 1 - m.1) 0 from rfl,
      Combinatorics.MotzkinPath.step_append_left, Combinatorics.MotzkinPath.step_elevate_zero]
  have hstep_mid : ∀ i : Fin m.1, ω.step ⟨i.1 + 1, by omega⟩ = ω₁.step i := fun i ↦ by
    dsimp [ω]; rw [Combinatorics.MotzkinPath.step_cast,
      show Fin.cast hlen.symm ⟨i.1 + 1, by omega⟩ =
        Fin.castAdd (n - 1 - m.1) i.castSucc.succ from rfl,
      Combinatorics.MotzkinPath.step_append_left,
      Combinatorics.MotzkinPath.step_elevate_succ_castSucc]
  have hstep_last : ω.step ⟨m.1 + 1, by omega⟩ = .down := by
    dsimp [ω]; rw [Combinatorics.MotzkinPath.step_cast,
      show Fin.cast hlen.symm ⟨m.1 + 1, by omega⟩ =
        Fin.castAdd (n - 1 - m.1) (Fin.last (m.1 + 1)) from Fin.ext rfl,
      Combinatorics.MotzkinPath.step_append_left, Combinatorics.MotzkinPath.step_elevate_last]
  change IsMotzkinBallot (n + 1) (k + 1) ω ↔ IsMotzkinBallot m.1 k ω₁
  rw [isMotzkinBallot_iff, isMotzkinBallot_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, hall⟩ | ⟨_, hlt, hklt, hdown⟩⟩
    · exact absurd (hall 0) (by rw [hstep0]; decide)
    · refine ⟨hk, ?_⟩
      rcases lt_trichotomy m.1 (k - 1) with _ | hmeq | _
      · exact absurd hstep_last (hlt ⟨m.1 + 1, by omega⟩ (by simp; omega))
      · exact Or.inl ⟨hmeq, all_level_of_motzkin_no_down ω₁ fun i ↦ by
          rw [← hstep_mid i]; exact hlt ⟨i.1 + 1, by omega⟩ (by simp; omega)⟩
      · refine Or.inr ⟨by omega, fun j hj ↦ by
          rw [← hstep_mid j]; exact hlt ⟨j.1 + 1, by omega⟩ (by simp; omega), ⟨by omega, ?_⟩⟩
        have heq : (⟨k + 1 - 1, hklt⟩ : Fin (n + 1)) = ⟨(k - 1) + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [← hstep_mid ⟨k - 1, by omega⟩, ← heq, hdown]
  · rintro ⟨_, hcase⟩
    have hpre : ∀ (hkm : k - 1 ≤ m.1) (hnod : ∀ i : Fin m.1, i.1 < k - 1 → ω₁.step i ≠ .down),
        ∀ j : Fin (n + 1), j.1 < k + 1 - 1 → ω.step j ≠ .down := by
      intro _ hnod j hj
      rcases Nat.eq_zero_or_pos j.1 with hj0 | _
      · rw [show j = 0 from Fin.ext hj0, hstep0]; decide
      · let i : Fin m.1 := ⟨j.1 - 1, by omega⟩
        rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega), hstep_mid i]
        exact hnod i (by simp [i]; omega)
    rcases hcase with ⟨_, hall⟩ | ⟨_, hlt, hm1, hdown⟩
    · refine ⟨by omega, Or.inr ⟨by omega,
        hpre (by omega) (fun i _ ↦ by rw [hall i]; decide), ⟨by omega, ?_⟩⟩⟩
      rw [show (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨m.1 + 1, by omega⟩ from
        Fin.ext (by simp; omega), hstep_last]
    · refine ⟨by omega, Or.inr ⟨by omega, hpre (by omega) hlt, ⟨by omega, ?_⟩⟩⟩
      rw [show (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨(k - 1) + 1, by omega⟩ from
        Fin.ext (by simp; omega), hstep_mid ⟨k - 1, hm1⟩, hdown]

/-- First-return decomposition on Motzkin ballot paths $\mathcal{T}_{n+1, k+1}$ for `1 ≤ k`. -/
def motzkinBallotEquivSucc (n k : ℕ) (hk : 1 ≤ k) :
    MotzkinBallotPath (n + 1) (k + 1) ≃
      MotzkinBallotPath n k ⊕
        Σ m : Fin n, MotzkinBallotPath m.1 k × MotzkinListWord (n - 1 - m.1) :=
  let P_rhs :
      Combinatorics.MotzkinPath n 0 0 ⊕
        (Σ m : Fin n, Combinatorics.MotzkinPath m.1 0 0 ×
          Combinatorics.MotzkinPath (n - 1 - m.1) 0 0) → Prop
    | Sum.inl tail => IsMotzkinBallot n k tail
    | Sum.inr ⟨m, ω₁, _⟩ => IsMotzkinBallot m.1 k ω₁
  let e1 : MotzkinBallotPath (n + 1) (k + 1) ≃ { x // P_rhs x } :=
    ((Combinatorics.motzkinFirstReturnEquiv n).symm.subtypeEquiv fun
      | Sum.inl tail => by
        rw [Combinatorics.motzkinFirstReturnEquiv_symm_inl]
        have h := isMotzkinBallot_cons_level_iff hk
          (Combinatorics.MotzkinStep.nextHeight?_level 0) tail
        simpa [Combinatorics.MotzkinPath.castHeight_rfl] using h.symm
      | Sum.inr ⟨m, ω₁, ω₂⟩ => by
        rw [Combinatorics.motzkinFirstReturnEquiv_symm_inr]
        exact (isMotzkinBallot_elevate_append_iff hk m ω₁ ω₂).symm).symm
  let e2 : { x // P_rhs x } ≃
      MotzkinBallotPath n k ⊕
        Σ m : Fin n, MotzkinBallotPath m.1 k × MotzkinListWord (n - 1 - m.1) :=
    { toFun := fun
        | ⟨Sum.inl tail, h⟩ => Sum.inl ⟨tail, h⟩
        | ⟨Sum.inr ⟨m, ω₁, ω₂⟩, h⟩ =>
          Sum.inr ⟨m, ⟨ω₁, h⟩, (motzkinListEquivMotzkinPath _).symm ω₂⟩
      invFun := fun
        | Sum.inl M => ⟨Sum.inl M.1, M.2⟩
        | Sum.inr ⟨m, M₁, M₂⟩ => ⟨Sum.inr ⟨m, M₁.1, motzkinListEquivMotzkinPath _ M₂⟩, M₁.2⟩
      left_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr ⟨_, _, _⟩, _⟩ => by
          refine Subtype.ext ?_; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr ⟨_, _, _⟩ => by dsimp only; rw [Equiv.symm_apply_apply] }
  e1.trans e2

@[simp] theorem motzkinBallotEquivSucc_symm_inl (n k : ℕ) (hk : 1 ≤ k)
    (M : MotzkinBallotPath n k) :
    ((motzkinBallotEquivSucc n k hk).symm (Sum.inl M)).1 =
      Combinatorics.MotzkinPath.cons .level
        (Combinatorics.MotzkinStep.nextHeight?_level 0) M.1 := by
  unfold motzkinBallotEquivSucc; simp [Combinatorics.motzkinFirstReturnEquiv_symm_inl]

@[simp] theorem motzkinBallotEquivSucc_symm_inr (n k : ℕ) (hk : 1 ≤ k) (m : Fin n)
    (M₁ : MotzkinBallotPath m.1 k) (M₂ : MotzkinListWord (n - 1 - m.1)) :
    ((motzkinBallotEquivSucc n k hk).symm (Sum.inr ⟨m, M₁, M₂⟩)).1 =
      (M₁.1.elevate.append (motzkinListEquivMotzkinPath (n - 1 - m.1) M₂)).cast
        (by have := m.isLt; omega) := by
  unfold motzkinBallotEquivSucc; simp [Combinatorics.motzkinFirstReturnEquiv_symm_inr]

/-- Recurrence for the Motzkin ballot numbers $T_{n+1, k+1}$ when `1 ≤ k`. -/
theorem motzkinBallot_succ_succ (n k : ℕ) (hk : 1 ≤ k) :
    motzkinBallot (n + 1) (k + 1) =
      motzkinBallot n k + ∑ m ∈ Finset.range n, motzkinBallot m k * Nat.motzkin (n - 1 - m) := by
  rw [motzkinBallot_def, Fintype.card_congr (motzkinBallotEquivSucc n k hk), Fintype.card_sum,
    Fintype.card_sigma, ← motzkinBallot_def]
  congr 1; simp_rw [Fintype.card_prod, ← motzkinBallot_def, card_motzkinListWord]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ motzkinBallot m k * Nat.motzkin (n - 1 - m)) n

/-- Exact evaluation of $T_{n,2}$. -/
theorem motzkinBallot_two (n : ℕ) :
    motzkinBallot n 2 = if n = 0 then 0 else if n = 1 then 1 else Nat.motzkin (n - 2) := by
  rcases n with _ | _ | n
  · simp [motzkinBallot_zero_of_two_le (k := 2) le_rfl]
  · simp [motzkinBallot_succ_succ 0 1 le_rfl, motzkinBallot_one]
  · rw [motzkinBallot_succ_succ (n + 1) 1 le_rfl]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, motzkinBallot_one,
      Nat.reduceSubDiff]
    rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (fun h0 ↦ by simp at h0)]
    simp

/-- Generating function for the Motzkin ballot numbers: for any commutative ring $R$
and `1 ≤ k`, $\sum_{n=0}^{\infty} T_{n,k} X^n = (1 + X M_R(X))^{k-1} X^{k-1}$. -/
theorem motzkinBallotSeries_eq {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (motzkinBallot n k : R)) =
      (1 + PowerSeries.X * PowerSeries.motzkinSeries R) ^ (k - 1) * PowerSeries.X ^ (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  simp only [Nat.add_sub_cancel]
  induction k' with
  | zero => ext n; simp [motzkinBallot_one, PowerSeries.coeff_one]
  | succ k' ih =>
    have hstep : PowerSeries.mk (fun n ↦ (motzkinBallot n (k' + 2) : R)) =
        PowerSeries.X * (1 + PowerSeries.X * PowerSeries.motzkinSeries R) *
          PowerSeries.mk (fun n ↦ (motzkinBallot n (k' + 1) : R)) := by
      ext n; rcases n with _ | n
      · simp [motzkinBallot_zero_of_two_le (k := k' + 2) (by omega), mul_assoc]
      · let B : PowerSeries R := PowerSeries.mk fun m ↦ (motzkinBallot m (k' + 1) : R)
        have hmul : PowerSeries.X * (1 + PowerSeries.X * PowerSeries.motzkinSeries R) * B =
            PowerSeries.X * (B + PowerSeries.X * (B * PowerSeries.motzkinSeries R)) := by ring
        rw [PowerSeries.coeff_mk, hmul, PowerSeries.coeff_succ_X_mul, map_add,
          motzkinBallot_succ_succ n (k' + 1) (by omega), Nat.cast_add, Nat.cast_sum]
        congr 1
        · simp [B]
        · rcases n with _ | n
          · simp
          · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
                PowerSeries.coeff x B * PowerSeries.coeff y (PowerSeries.motzkinSeries R))]
            exact Finset.sum_congr rfl fun m _ ↦ by simp [B, Nat.cast_mul]
    rw [hstep, ih]; ring

/-! ### Decomposition $P \mapsto (P_r, P_s)$ (`PrPs`) and Example `exBreakM` -/

private def prPsEnd (r : ℕ) (w : List Combinatorics.MotzkinStep) : ℕ :=
  if h : r - 1 ≤ w.length then
    ((Finset.Icc (r - 1) w.length).filter
      (fun t ↦ t = w.length ∨ prefixHeight w (t + 1) < prefixHeight w (r - 1))).min'
      ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h, le_rfl⟩, Or.inl rfl⟩⟩
  else w.length

private lemma prPsEnd_eq_min' {r : ℕ} {w : List Combinatorics.MotzkinStep}
    (hrw : r - 1 ≤ w.length) :
    let S := (Finset.Icc (r - 1) w.length).filter
      (fun t ↦ t = w.length ∨ prefixHeight w (t + 1) < prefixHeight w (r - 1))
    prPsEnd r w = S.min' ⟨w.length,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrw, le_rfl⟩, Or.inl rfl⟩⟩ := by
  intro S; unfold prPsEnd; split_ifs; rfl

private lemma prPsEnd_spec {r : ℕ} {w : List Combinatorics.MotzkinStep}
    (hm : IsMotzkinStepList w) (hrw : r - 1 ≤ w.length) :
    (r - 1 ≤ prPsEnd r w ∧ prPsEnd r w ≤ w.length) ∧
      (∀ j, r - 1 ≤ j → j ≤ prPsEnd r w → prefixHeight w (r - 1) ≤ prefixHeight w j) ∧
      prefixHeight w (prPsEnd r w) = prefixHeight w (r - 1) ∧
      (prPsEnd r w < w.length → w[prPsEnd r w]? = some .down) ∧
      (prPsEnd r w = w.length → prefixHeight w (r - 1) = 0) := by
  let S : Finset ℕ := (Finset.Icc (r - 1) w.length).filter
    (fun t ↦ t = w.length ∨ prefixHeight w (t + 1) < prefixHeight w (r - 1))
  have hS_ne : S.Nonempty :=
    ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrw, le_rfl⟩, Or.inl rfl⟩⟩
  rw [prPsEnd_eq_min' hrw]; set t := S.min' hS_ne
  have ht_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  have ht_icc := Finset.mem_Icc.mp ht_mem.1
  have hge : ∀ j, r - 1 ≤ j → j ≤ t → prefixHeight w (r - 1) ≤ prefixHeight w j := by
    intro j hj1 hj2; induction j with
    | zero => rw [show r - 1 = 0 by omega]
    | succ j _ =>
      rcases eq_or_lt_of_le hj1 with hjeq | _
      · rw [← hjeq]
      · have hjnot : j ∉ S := fun hm' ↦
          not_lt_of_ge (Finset.min'_le S j hm') (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj2)
        simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_or, not_lt] at hjnot
        exact (hjnot ⟨by omega, by omega⟩).2
  have hm_delta := (isMotzkinStepList_iff_delta w).mp hm
  have hzero : t = w.length → prefixHeight w (r - 1) = 0 := by
    intro htw; by_contra hne
    have hpos : 0 < prefixHeight w (r - 1) :=
      lt_of_le_of_ne (hm_delta.1 (r - 1) hrw) (Ne.symm hne)
    have hrlt : r - 1 < w.length := by
      rcases lt_or_eq_of_le hrw with h | heq
      · exact h
      · rw [heq, prefixHeight_length, hm_delta.2] at hpos; omega
    have hmem : w.length - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩, Or.inr (by
        rw [Nat.sub_add_cancel (by omega), prefixHeight_length, hm_delta.2]; exact hpos)⟩
    have := Finset.min'_le S (w.length - 1) hmem; omega
  have hlt_down : t < w.length →
      prefixHeight w t = prefixHeight w (r - 1) ∧ w[t]? = some .down := by
    intro hlt; rcases ht_mem.2 with _ | hdrop
    · omega
    · have := hge t ht_icc.1 le_rfl; rw [prefixHeight_succ hlt] at hdrop
      have hstep : w[t] = .down := by
        cases hs : w[t] with
        | up => rw [hs, Combinatorics.MotzkinStep.delta_up] at hdrop; omega
        | level => rw [hs, Combinatorics.MotzkinStep.delta_level] at hdrop; omega
        | down => rfl
      rw [hstep, Combinatorics.MotzkinStep.delta_down] at hdrop
      exact ⟨by omega, by rw [List.getElem?_eq_getElem hlt, hstep]⟩
  refine ⟨ht_icc, hge, ?_, fun hlt ↦ (hlt_down hlt).2, hzero⟩
  rcases eq_or_lt_of_le (show t ≤ w.length from ht_icc.2) with heq | hlt
  · rw [show prefixHeight w t = 0 by rw [heq, prefixHeight_length, hm_delta.2], hzero heq]
  · exact (hlt_down hlt).1

private lemma take_drop_eq_subslice {α : Type*} (w : List α) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ (w.drop a).take (b - a) = w.take b := by
  rw [show w.take b = (w.take b).take a ++ (w.take b).drop a from (List.take_append_drop a _).symm,
    List.take_take, Nat.min_eq_left hab, List.drop_take]

private lemma prefixHeight_drop_eq {w : List Combinatorics.MotzkinStep} {t k : ℕ}
    (ht : t ≤ w.length) :
    prefixHeight (w.drop t) k = prefixHeight w (t + k) - prefixHeight w t := by
  have h1 := prefixHeight_append_right (w.take t) (w.drop t) k
  rw [show (w.take t).length = t by simp [ht], List.take_append_drop] at h1
  change prefixHeight w (t + k) = prefixHeight w t + prefixHeight (w.drop t) k at h1; omega

private lemma getElem?_append_three_left {α : Type*} (a b c : List α) {i : ℕ}
    (hi : i < a.length) : (a ++ b ++ c)[i]? = a[i]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi]

private lemma getElem?_append_three_mid {α : Type*} (a b c : List α) {i : ℕ}
    (hi1 : a.length ≤ i) (hi2 : i < a.length + b.length) :
    (a ++ b ++ c)[i]? = b[i - a.length]? := by
  rw [List.getElem?_append_left (by simp only [List.length_append]; exact hi2),
    List.getElem?_append_right hi1]

private lemma getElem?_append_three_right {α : Type*} (a b c : List α) {i : ℕ}
    (hi : a.length + b.length ≤ i) :
    (a ++ b ++ c)[i]? = c[i - (a.length + b.length)]? := by
  rw [List.getElem?_append_right (by simp only [List.length_append]; exact hi), List.length_append]

private lemma take_append_eq_of_length {α : Type*} (a b : List α) {i : ℕ} (hi : a.length = i) :
    (a ++ b).take i = a := by
  rw [List.take_append_of_le_length hi.ge, List.take_of_length_le hi.le]

private lemma drop_append_eq_of_length {α : Type*} (a b : List α) {i : ℕ} (hi : a.length = i) :
    (a ++ b).drop i = b := by
  rw [List.drop_append_of_le_length hi.ge, List.drop_eq_nil_of_le hi.le, List.nil_append]

private lemma ballot_props {n k : ℕ} {w : List Combinatorics.MotzkinStep}
    (hw : w.length = n) (hb : IsMotzkinBallotList n k w) :
    1 ≤ k ∧ k - 1 ≤ n ∧ (n = k - 1 → ∀ c ∈ w, c = .level) ∧
      (∀ j < k - 1, w[j]? ≠ some .down) ∧ (k ≤ n → w[k - 1]? = some .down) := by
  rcases (isMotzkinBallotList_iff n k w).mp hb with ⟨hk, ⟨_, hall⟩ | ⟨_, hnod, hlast⟩⟩
  · refine ⟨hk, by omega, fun _ ↦ hall, fun j hj heqd ↦ ?_, fun _ ↦ by omega⟩
    have hjw : j < w.length := by omega
    rw [List.getElem?_eq_getElem hjw] at heqd
    have := hall _ (List.getElem_mem hjw); rw [Option.some.inj heqd] at this; cases this
  · exact ⟨hk, by omega, fun _ ↦ by omega, hnod, fun _ ↦ hlast⟩

private lemma isMotzkinBallotList_of_no_down {n k : ℕ} {w : List Combinatorics.MotzkinStep}
    (hk : 1 ≤ k) (hw : w.length = n) (hm : IsMotzkinStepList w) (hkn : k - 1 ≤ n)
    (hnod : ∀ j < k - 1, w[j]? ≠ some .down) (hlast : k ≤ n → w[k - 1]? = some .down) :
    IsMotzkinBallotList n k w := by
  rw [isMotzkinBallotList_iff]; refine ⟨hk, ?_⟩
  rcases eq_or_lt_of_le hkn with heq | _
  · refine Or.inl ⟨heq.symm, isMotzkinStepList_of_no_down_delta_zero (fun c hc ↦ ?_)
      ((isMotzkinStepList_iff_delta w).mp hm).2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact fun hcd ↦ hnod i (by omega) (by rw [List.getElem?_eq_getElem hi, hcd])
  · exact Or.inr ⟨by omega, hnod, hlast (by omega)⟩

private lemma length_eq_zero_of_ballot_one {l : ℕ} {w : List Combinatorics.MotzkinStep}
    (hw : w.length = l) (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList l 1 w) :
    l = 0 := by
  by_contra hl0; have hlast := (ballot_props hw hb).2.2.2.2 (by omega)
  cases w with
  | nil => simp at hw; omega
  | cons _ as =>
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hlast
    have h1 := ((isMotzkinStepList_iff_delta (_ :: as)).mp hm).1 1 (by simp)
    simp [prefixHeight, hlast, listDelta] at h1

private lemma prPs_bounds {n r s l : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (hl : r - 1 ≤ l ∧ l ≤ n - s + 1) {wr : List Combinatorics.MotzkinStep}
    (hw : wr.length = l) (hm : IsMotzkinStepList wr) (hb : IsMotzkinBallotList l r wr) :
    l + (s - 1) ≤ n := by
  rcases le_or_gt s n with _ | _
  · omega
  · have hr1 : r = 1 := by omega
    have := length_eq_zero_of_ballot_one hw hm (hr1 ▸ hb); omega

private lemma prPs_fwd_motzkin {r : ℕ} {w : List Combinatorics.MotzkinStep}
    (hm : IsMotzkinStepList w) (hrw : r - 1 ≤ w.length) :
    let t := prPsEnd r w; let ws := (w.drop (r - 1)).take (t - (r - 1))
    let wr := w.take (r - 1) ++ w.drop t
    IsMotzkinStepList ws ∧ IsMotzkinStepList wr := by
  obtain ⟨⟨hrt, htn⟩, hge, hht, _, _⟩ := prPsEnd_spec hm hrw
  set t := prPsEnd r w; set ws := (w.drop (r - 1)).take (t - (r - 1))
  set wr := w.take (r - 1) ++ w.drop t
  change IsMotzkinStepList ws ∧ IsMotzkinStepList wr
  have hws_len : ws.length = t - (r - 1) := by
    simp only [ws, List.length_take, List.length_drop]; omega
  have htake_t : w.take (r - 1) ++ ws = w.take t := take_drop_eq_subslice w hrt
  have hm_delta := (isMotzkinStepList_iff_delta w).mp hm
  have hlen1 : (w.take (r - 1)).length = r - 1 := by simp [hrw]
  refine ⟨(isMotzkinStepList_iff_delta ws).mpr ⟨fun i hi ↦ ?_, ?_⟩,
      (isMotzkinStepList_iff_delta wr).mpr ⟨fun i hi ↦ ?_, ?_⟩⟩
  · rw [hws_len] at hi
    have htake_i : w.take (r - 1) ++ ws.take i = w.take ((r - 1) + i) := by
      rw [show ws.take i = (w.drop (r - 1)).take i by simp [ws, List.take_take, hi]]
      have := take_drop_eq_subslice w (a := r - 1) (b := (r - 1) + i) (by omega)
      rwa [Nat.add_sub_cancel_left] at this
    have := hge ((r - 1) + i) (by omega) (by omega)
    have h2 : prefixHeight w (r - 1) + prefixHeight ws i = prefixHeight w (r - 1 + i) := by
      rw [prefixHeight, prefixHeight, prefixHeight, ← listDelta_append, htake_i]
    omega
  · have h1 : prefixHeight w (r - 1) + listDelta ws = prefixHeight w t := by
      rw [prefixHeight, prefixHeight, ← listDelta_append, htake_t]
    omega
  · rcases le_or_gt i (r - 1) with hir | hri
    · rw [prefixHeight_append_left (by omega)]
      simpa [prefixHeight, List.take_take, Nat.min_eq_left hir] using hm_delta.1 i (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hri.le
      dsimp only [wr] at hi; simp only [List.length_append, hlen1, List.length_drop] at hi
      have hpa := prefixHeight_append_right (w.take (r - 1)) (w.drop t) k
      rw [hlen1] at hpa; rw [hpa, prefixHeight_drop_eq htn]
      have h0 := hm_delta.1 (t + k) (by omega)
      rw [show listDelta (w.take (r - 1)) = prefixHeight w (r - 1) from rfl, hht]; omega
  · have h1 : prefixHeight w t + listDelta (w.drop t) = 0 := by
      rw [prefixHeight, ← listDelta_append, List.take_append_drop, hm_delta.2]
    rw [listDelta_append, show listDelta (w.drop t) = -prefixHeight w t by omega, hht]
    exact add_neg_cancel _

private lemma prPs_fwd_props {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    {w : List Combinatorics.MotzkinStep} (hw : w.length = n)
    (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList n (r + s - 1) w) :
    let t := prPsEnd r w; let ws := (w.drop (r - 1)).take (t - (r - 1))
    let wr := w.take (r - 1) ++ w.drop t
    (r - 1 ≤ wr.length ∧ wr.length ≤ n - s + 1) ∧ ws.length = n - wr.length ∧
      IsMotzkinStepList wr ∧ IsMotzkinBallotList wr.length r wr ∧
      IsMotzkinStepList ws ∧ IsMotzkinBallotList ws.length s ws ∧
      wr.take (r - 1) ++ ws ++ wr.drop (r - 1) = w := by
  have hrw : r - 1 ≤ w.length := by omega
  have hlen1 : (w.take (r - 1)).length = r - 1 := by simp [hrw]
  obtain ⟨⟨hrt, htn⟩, _, _, hdown, _⟩ := prPsEnd_spec hm hrw
  obtain ⟨hws_m, hwr_m⟩ := prPs_fwd_motzkin hm hrw
  set t := prPsEnd r w; set ws := (w.drop (r - 1)).take (t - (r - 1))
  set wr := w.take (r - 1) ++ w.drop t
  have hws_len : ws.length = t - (r - 1) := by
    simp only [ws, List.length_take, List.length_drop]; omega
  have hwr_len : wr.length = n - (t - (r - 1)) := by
    simp only [wr, List.length_append, hlen1, List.length_drop]; omega
  have ⟨_, _, _, hnod, hlast⟩ := ballot_props hw hb
  have htr : r + s - 2 ≤ t := by by_contra hlt; exact hnod t (by omega) (hdown (by omega))
  have hws_b : IsMotzkinBallotList ws.length s ws := by
    refine isMotzkinBallotList_of_no_down hs rfl hws_m (by omega) (fun j hj ↦ ?_) (fun _ ↦ ?_)
    · simp only [ws, List.getElem?_take, show j < t - (r - 1) by omega, ↓reduceIte,
        List.getElem?_drop]; exact hnod (r - 1 + j) (by omega)
    · simp only [ws, List.getElem?_take, show s - 1 < t - (r - 1) by omega, ↓reduceIte,
        List.getElem?_drop, show r - 1 + (s - 1) = r + s - 1 - 1 by omega]; exact hlast (by omega)
  have hwr_b : IsMotzkinBallotList wr.length r wr := by
    refine isMotzkinBallotList_of_no_down hr rfl hwr_m (by omega) (fun j hj ↦ ?_) (fun _ ↦ ?_)
    · rw [List.getElem?_append_left (by rw [hlen1]; exact hj)]
      simp only [List.getElem?_take, hj, ↓reduceIte]; exact hnod j (by omega)
    · rw [List.getElem?_append_right (by rw [hlen1]), hlen1, Nat.sub_self, List.getElem?_drop,
        Nat.add_zero]; exact hdown (by omega)
  have hcomp : wr.take (r - 1) ++ ws ++ wr.drop (r - 1) = w := by
    rw [take_append_eq_of_length _ _ hlen1, drop_append_eq_of_length _ _ hlen1,
      take_drop_eq_subslice w hrt, List.take_append_drop]
  exact ⟨⟨by rw [hwr_len]; omega, by rw [hwr_len]; omega⟩, by rw [hws_len, hwr_len]; omega,
    hwr_m, hwr_b, hws_m, hws_b, hcomp⟩

private lemma prPs_rev_motzkin {n r l : ℕ} (hl1 : r - 1 ≤ l) (hln : l ≤ n)
    {wr ws : List Combinatorics.MotzkinStep} (hwr_len : wr.length = l)
    (hwr_m : IsMotzkinStepList wr) (hws_len : ws.length = n - l)
    (hws_m : IsMotzkinStepList ws) :
    let w := wr.take (r - 1) ++ ws ++ wr.drop (r - 1)
    w.length = n ∧ IsMotzkinStepList w := by
  set w := wr.take (r - 1) ++ ws ++ wr.drop (r - 1)
  have hrw : r - 1 ≤ wr.length := by omega
  have hlen1 : (wr.take (r - 1)).length = r - 1 := by simp [hrw]
  have hlen12 : (wr.take (r - 1) ++ ws).length = r - 1 + ws.length := by simp [hlen1]
  have hw_len : w.length = n := by
    simp only [w, List.length_append, List.length_take, List.length_drop, hwr_len, hws_len]; omega
  have hm_r := (isMotzkinStepList_iff_delta wr).mp hwr_m
  have hm_s := (isMotzkinStepList_iff_delta ws).mp hws_m
  refine ⟨hw_len, (isMotzkinStepList_iff_delta w).mpr ⟨fun i hi ↦ ?_, ?_⟩⟩
  · rcases le_or_gt i (r - 1) with hi1 | hi1
    · rw [show w = wr.take (r - 1) ++ (ws ++ wr.drop (r - 1)) from List.append_assoc _ _ _,
        prefixHeight_append_left (by omega)]
      simpa [prefixHeight, List.take_take, Nat.min_eq_left hi1] using hm_r.1 i (by omega)
    · rcases le_or_gt i (r - 1 + ws.length) with hi2 | hi2
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi1.le
        rw [prefixHeight_append_left (by omega)]
        have hpa := prefixHeight_append_right (wr.take (r - 1)) ws j; rw [hlen1] at hpa; rw [hpa]
        have := hm_r.1 (r - 1) hrw; simp only [prefixHeight] at this
        have := hm_s.1 j (by omega); omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi2.le
        have hpa := prefixHeight_append_right (wr.take (r - 1) ++ ws) (wr.drop (r - 1)) j
        rw [hlen12] at hpa; rw [hpa, listDelta_append, hm_s.2, add_zero, prefixHeight_drop_eq hrw]
        have h0 : listDelta (wr.take (r - 1)) = prefixHeight wr (r - 1) := by simp [prefixHeight]
        have := hm_r.1 (r - 1 + j) (by omega); omega
  · rw [listDelta_append, listDelta_append, hm_s.2, add_zero, ← listDelta_append,
      List.take_append_drop, hm_r.2]

private lemma prPs_rev_ballot {n r s l : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hl1 : r - 1 ≤ l) (hl_add : l + (s - 1) ≤ n)
    {wr ws : List Combinatorics.MotzkinStep} (hwr_len : wr.length = l)
    (hwr_b : IsMotzkinBallotList l r wr) (hws_len : ws.length = n - l)
    (hws_b : IsMotzkinBallotList (n - l) s ws)
    (hm_w : IsMotzkinStepList (wr.take (r - 1) ++ ws ++ wr.drop (r - 1))) :
    IsMotzkinBallotList n (r + s - 1) (wr.take (r - 1) ++ ws ++ wr.drop (r - 1)) := by
  set w := wr.take (r - 1) ++ ws ++ wr.drop (r - 1)
  have hw_len : w.length = n := by
    simp only [w, List.length_append, List.length_take, List.length_drop, hwr_len, hws_len]; omega
  have hlen1 : (wr.take (r - 1)).length = r - 1 := by simp [hwr_len, hl1]
  have ⟨_, _, _, hnod_r, hlast_r⟩ := ballot_props hwr_len hwr_b
  have ⟨_, _, _, hnod_s, hlast_s⟩ := ballot_props hws_len hws_b
  refine isMotzkinBallotList_of_no_down (by omega) hw_len hm_w (by omega) (fun j hj ↦ ?_) ?_
  · rcases lt_or_ge j (r - 1) with hjr | hrj
    · rw [getElem?_append_three_left _ _ _ (by omega)]
      simp only [List.getElem?_take, hjr, ↓reduceIte]; exact hnod_r j hjr
    · rw [getElem?_append_three_mid _ _ _ (by rw [hlen1]; exact hrj)
        (by rw [hlen1, hws_len]; omega), hlen1]; exact hnod_s (j - (r - 1)) (by omega)
  · intro _
    rcases lt_or_eq_of_le (show s - 1 ≤ n - l by omega) with _ | _
    · rw [getElem?_append_three_mid _ _ _ (by rw [hlen1]; omega) (by rw [hlen1, hws_len]; omega),
        hlen1, show r + s - 1 - 1 - (r - 1) = s - 1 by omega]; exact hlast_s (by omega)
    · rw [getElem?_append_three_right _ _ _ (by rw [hlen1, hws_len]; omega), hlen1, hws_len,
        show r + s - 1 - 1 - (r - 1 + (n - l)) = 0 by omega, List.getElem?_drop, Nat.add_zero]
      exact hlast_r (by omega)

private lemma prPsEnd_rev_eq {n r s l : ℕ} (hs : 1 ≤ s)
    (hl1 : r - 1 ≤ l) (hl_add : l + (s - 1) ≤ n)
    {wr ws : List Combinatorics.MotzkinStep} (hwr_len : wr.length = l)
    (hwr_m : IsMotzkinStepList wr) (hwr_b : IsMotzkinBallotList l r wr)
    (hws_len : ws.length = n - l) (hws_m : IsMotzkinStepList ws) :
    prPsEnd r (wr.take (r - 1) ++ ws ++ wr.drop (r - 1)) = r - 1 + ws.length := by
  set w := wr.take (r - 1) ++ ws ++ wr.drop (r - 1)
  obtain ⟨hw_len, hm_w⟩ := prPs_rev_motzkin hl1 (by omega) hwr_len hwr_m hws_len hws_m
  have hrw : r - 1 ≤ wr.length := by omega
  have hlen1 : (wr.take (r - 1)).length = r - 1 := by simp [hrw]
  have hlen12 : (wr.take (r - 1) ++ ws).length = r - 1 + ws.length := by simp [hlen1]
  have hrw' : r - 1 ≤ w.length := by rw [hw_len]; omega
  obtain ⟨⟨hrt, htn⟩, _, hht, hdown, _⟩ := prPsEnd_spec hm_w hrw'
  change r - 1 ≤ prPsEnd r w at hrt; change prPsEnd r w ≤ w.length at htn
  change prefixHeight w (prPsEnd r w) = prefixHeight w (r - 1) at hht
  change prPsEnd r w < w.length → w[prPsEnd r w]? = some .down at hdown
  have hpref_r : prefixHeight w (r - 1) = listDelta (wr.take (r - 1)) := by
    rw [show w = wr.take (r - 1) ++ (ws ++ wr.drop (r - 1)) from List.append_assoc _ _ _,
      prefixHeight_append_left (by rw [hlen1])]; simp [prefixHeight, List.take_take]
  have ⟨_, _, hall_r, _, hlast_r⟩ := ballot_props hwr_len hwr_b
  have hm_s := (isMotzkinStepList_iff_delta ws).mp hws_m
  rcases eq_or_lt_of_le hl1 with hlr | _
  · have h0 : prefixHeight w (r - 1) = 0 := by
      rw [hpref_r]
      exact listDelta_eq_zero_of_all_level fun c hc ↦ hall_r hlr.symm c (List.mem_of_mem_take hc)
    have hmin_ge : w.length ≤ prPsEnd r w := not_lt.mp fun hlt' ↦ by
      have hd := hdown hlt'; rw [List.getElem?_eq_getElem hlt'] at hd
      have h1 := prefixHeight_succ hlt'
      rw [Option.some.inj hd, Combinatorics.MotzkinStep.delta_down, hht, h0] at h1
      have := ((isMotzkinStepList_iff_delta w).mp hm_w).1 (prPsEnd r w + 1) (by omega); omega
    rw [le_antisymm htn hmin_ge]; dsimp only [w]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.length_append, hlen1]
  · have hdown_r : wr[r - 1]? = some .down := hlast_r (by omega)
    set t0 := r - 1 + ws.length
    have ht0_lt : t0 < w.length := by dsimp only [t0]; rw [hw_len, hws_len]; omega
    have ht0_ht : prefixHeight w t0 = prefixHeight w (r - 1) := by
      rw [prefixHeight_append_left (by rw [hlen12])]
      have hpa := prefixHeight_append_right (wr.take (r - 1)) ws ws.length
      rw [hlen1] at hpa; rw [hpa, prefixHeight_length, hm_s.2, add_zero, hpref_r]
    have ht0_down : w[t0]? = some .down := by
      rw [getElem?_append_three_right _ _ _ (by rw [hlen1]), hlen1, Nat.sub_self,
        List.getElem?_drop, Nat.add_zero]; exact hdown_r
    have ht0_mem : prefixHeight w (t0 + 1) < prefixHeight w (r - 1) := by
      rw [prefixHeight_succ ht0_lt, List.getElem?_eq_getElem ht0_lt] at *
      rw [Option.some.inj ht0_down, Combinatorics.MotzkinStep.delta_down, ht0_ht]
      have := ((isMotzkinStepList_iff_delta wr).mp hwr_m).1 r (by omega)
      have h2 := prefixHeight_succ (w := wr) (i := r - 1) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at hdown_r
      rw [Option.some.inj hdown_r, Combinatorics.MotzkinStep.delta_down] at h2
      have h3 : prefixHeight wr (r - 1) = prefixHeight w (r - 1) := by rw [hpref_r]; rfl
      omega
    have hle_t0 : prPsEnd r w ≤ t0 := by
      rw [prPsEnd_eq_min' hrw']
      exact Finset.min'_le _ t0 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by dsimp only [t0]; omega, ht0_lt.le⟩, Or.inr ht0_mem⟩)
    have hge_t0 : t0 ≤ prPsEnd r w := not_lt.mp fun hlt ↦ by
      have ht_lt : prPsEnd r w < w.length := lt_trans hlt ht0_lt
      have hnext := prefixHeight_succ ht_lt
      have hd := hdown ht_lt; rw [List.getElem?_eq_getElem ht_lt] at hd
      rw [Option.some.inj hd, Combinatorics.MotzkinStep.delta_down, hht] at hnext
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_trans hrt (Nat.le_add_right _ 1))
      have hjws : j ≤ ws.length := by dsimp only [t0] at hlt; omega
      have hpa := prefixHeight_append_right (wr.take (r - 1)) ws j; rw [hlen1] at hpa
      have hpa2 : prefixHeight w (prPsEnd r w + 1) =
          listDelta (wr.take (r - 1)) + prefixHeight ws j := by
        rw [prefixHeight_append_left (by rw [hlen12]; dsimp only [t0] at hlt; omega), hj, hpa]
      have := hm_s.1 j hjws; rw [← hpref_r] at hpa2; omega
    exact le_antisymm hle_t0 hge_t0

private def prPsFwd {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (P : MotzkinBallotPath n (r + s - 1)) :
    Σ l : { l : ℕ // r - 1 ≤ l ∧ l ≤ n - s + 1 },
      MotzkinBallotPath l.1 r × MotzkinBallotPath (n - l.1) s :=
  let w := List.ofFn P.1.step; let t := prPsEnd r w
  let ws := (w.drop (r - 1)).take (t - (r - 1)); let wr := w.take (r - 1) ++ w.drop t
  let h := prPs_fwd_props hr hs hn List.length_ofFn (isMotzkinStepList_ofFn_step P.1)
    ((isMotzkinBallotList_ofFn_iff P.1).mpr P.2)
  ⟨⟨wr.length, h.1⟩, ofBallotList wr rfl h.2.2.1 h.2.2.2.1,
    ofBallotList ws h.2.1 h.2.2.2.2.1 (h.2.1 ▸ h.2.2.2.2.2.1)⟩

private lemma prPsFwd_fst_steps {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (P : MotzkinBallotPath n (r + s - 1)) :
    List.ofFn (prPsFwd hr hs hn P).2.1.1.step =
      (List.ofFn P.1.step).take (r - 1) ++
        (List.ofFn P.1.step).drop (prPsEnd r (List.ofFn P.1.step)) := by
  unfold prPsFwd; dsimp only; exact list_ofFn_ofBallotList _ _ _ _

private lemma prPsFwd_snd_steps {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (P : MotzkinBallotPath n (r + s - 1)) :
    List.ofFn (prPsFwd hr hs hn P).2.2.1.step =
      ((List.ofFn P.1.step).drop (r - 1)).take (prPsEnd r (List.ofFn P.1.step) - (r - 1)) := by
  unfold prPsFwd; dsimp only; exact list_ofFn_ofBallotList _ _ _ _

private def prPsRev {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (x : Σ l : { l : ℕ // r - 1 ≤ l ∧ l ≤ n - s + 1 },
      MotzkinBallotPath l.1 r × MotzkinBallotPath (n - l.1) s) :
    MotzkinBallotPath n (r + s - 1) :=
  let wr := List.ofFn x.2.1.1.step; let ws := List.ofFn x.2.2.1.step
  have hwr_m := isMotzkinStepList_ofFn_step x.2.1.1
  have hwr_b := (isMotzkinBallotList_ofFn_iff x.2.1.1).mpr x.2.1.2
  have hadd := prPs_bounds hr hs hn x.1.2 List.length_ofFn hwr_m hwr_b
  have hm := prPs_rev_motzkin x.1.2.1 (by omega) List.length_ofFn hwr_m List.length_ofFn
    (isMotzkinStepList_ofFn_step x.2.2.1)
  have hb := prPs_rev_ballot hr hs x.1.2.1 hadd List.length_ofFn hwr_b List.length_ofFn
    ((isMotzkinBallotList_ofFn_iff x.2.2.1).mpr x.2.2.2) hm.2
  ofBallotList (wr.take (r - 1) ++ ws ++ wr.drop (r - 1)) hm.1 hm.2 hb

private lemma heq_prod_of_steps {n r s : ℕ} {l₁ l₂ : { l : ℕ // r - 1 ≤ l ∧ l ≤ n - s + 1 }}
    (hl : l₁.1 = l₂.1) {Pr₁ : MotzkinBallotPath l₁.1 r} {Ps₁ : MotzkinBallotPath (n - l₁.1) s}
    {Pr₂ : MotzkinBallotPath l₂.1 r} {Ps₂ : MotzkinBallotPath (n - l₂.1) s}
    (hPr : List.ofFn Pr₁.1.step = List.ofFn Pr₂.1.step)
    (hPs : List.ofFn Ps₁.1.step = List.ofFn Ps₂.1.step) : HEq (Pr₁, Ps₁) (Pr₂, Ps₂) := by
  have hle : l₁ = l₂ := Subtype.ext hl; subst hle
  refine heq_of_eq (Prod.ext ?_ ?_) <;>
    (apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext i)
  · simpa using congrArg (·[i.1]?) hPr
  · simpa using congrArg (·[i.1]?) hPs

/-- Maximal-Motzkin-subpath decomposition: splitting $P \in \mathcal{T}_{n, r+s-1}$ at
its maximal Motzkin subpath $P_s$ starting at the $r$-th entry yields a bijection onto pairs
$(P_r, P_s) \in \mathcal{T}_{\ell, r} \times \mathcal{T}_{n-\ell, s}$ with
$r - 1 \le \ell \le n - s + 1$. -/
def prPsEquiv (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n) :
    MotzkinBallotPath n (r + s - 1) ≃
      Σ l : { l : ℕ // r - 1 ≤ l ∧ l ≤ n - s + 1 },
        MotzkinBallotPath l.1 r × MotzkinBallotPath (n - l.1) s where
  toFun := prPsFwd hr hs hn
  invFun := prPsRev hr hs hn
  left_inv P := by
    unfold prPsFwd prPsRev; dsimp only
    rw [ofBallotList_eq_iff, list_ofFn_ofBallotList, list_ofFn_ofBallotList]
    exact (prPs_fwd_props hr hs hn List.length_ofFn (isMotzkinStepList_ofFn_step P.1)
      ((isMotzkinBallotList_ofFn_iff P.1).mpr P.2)).2.2.2.2.2.2
  right_inv := fun ⟨⟨l, hl⟩, Pr, Ps⟩ => by
    set wr := List.ofFn Pr.1.step; set ws := List.ofFn Ps.1.step
    set w := wr.take (r - 1) ++ ws ++ wr.drop (r - 1)
    have hrev : List.ofFn (prPsRev hr hs hn ⟨⟨l, hl⟩, Pr, Ps⟩).1.step = w := by
      unfold prPsRev; dsimp only; exact list_ofFn_ofBallotList _ _ _ _
    have hadd := prPs_bounds hr hs hn hl List.length_ofFn (isMotzkinStepList_ofFn_step Pr.1)
      ((isMotzkinBallotList_ofFn_iff Pr.1).mpr Pr.2)
    have hend : prPsEnd r w = r - 1 + ws.length :=
      prPsEnd_rev_eq hs hl.1 hadd List.length_ofFn (isMotzkinStepList_ofFn_step Pr.1)
        ((isMotzkinBallotList_ofFn_iff Pr.1).mpr Pr.2) List.length_ofFn
        (isMotzkinStepList_ofFn_step Ps.1)
    have hlen1 : (wr.take (r - 1)).length = r - 1 := by simp [wr]; omega
    have hlen12 : (wr.take (r - 1) ++ ws).length = r - 1 + ws.length := by simp [hlen1]
    have hws_rec : (w.drop (r - 1)).take (prPsEnd r w - (r - 1)) = ws := by
      rw [hend, show w = wr.take (r - 1) ++ (ws ++ wr.drop (r - 1)) from List.append_assoc _ _ _,
        drop_append_eq_of_length _ _ hlen1, Nat.add_sub_cancel_left,
        take_append_eq_of_length _ _ rfl]
    have hwr_rec : w.take (r - 1) ++ w.drop (prPsEnd r w) = wr := by
      have h1 : w.take (r - 1) = wr.take (r - 1) := by
        rw [show w = wr.take (r - 1) ++ (ws ++ wr.drop (r - 1)) from List.append_assoc _ _ _,
          take_append_eq_of_length _ _ hlen1]
      rw [hend, h1, drop_append_eq_of_length _ _ hlen12, List.take_append_drop]
    have hPr : List.ofFn
        (prPsFwd hr hs hn (prPsRev hr hs hn ⟨⟨l, hl⟩, Pr, Ps⟩)).2.1.1.step = wr := by
      rw [prPsFwd_fst_steps, hrev]; exact hwr_rec
    have hPs : List.ofFn
        (prPsFwd hr hs hn (prPsRev hr hs hn ⟨⟨l, hl⟩, Pr, Ps⟩)).2.2.1.step = ws := by
      rw [prPsFwd_snd_steps, hrev]; exact hws_rec
    have hl_eq : (prPsFwd hr hs hn (prPsRev hr hs hn ⟨⟨l, hl⟩, Pr, Ps⟩)).1.1 = l := by
      have h := congrArg List.length hPr; simpa [wr] using h
    exact Sigma.ext (Subtype.ext hl_eq) (heq_prod_of_steps hl_eq hPr hPs)

@[simp] theorem prPsEquiv_symm_apply_steps (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : r + s - 2 ≤ n) (l : { l : ℕ // r - 1 ≤ l ∧ l ≤ n - s + 1 })
    (Pr : MotzkinBallotPath l.1 r) (Ps : MotzkinBallotPath (n - l.1) s) :
    List.ofFn ((prPsEquiv n r s hr hs hn).symm ⟨l, Pr, Ps⟩).1.step =
      (List.ofFn Pr.1.step).take (r - 1) ++ List.ofFn Ps.1.step ++
        (List.ofFn Pr.1.step).drop (r - 1) := by
  change List.ofFn (prPsRev hr hs hn ⟨l, Pr, Ps⟩).1.step = _
  unfold prPsRev; dsimp only; exact list_ofFn_ofBallotList _ _ _ _

theorem prPsEquiv_apply_steps_eq {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (P : MotzkinBallotPath n (r + s - 1)) :
    let res := prPsEquiv n r s hr hs hn P
    List.ofFn P.1.step =
      (List.ofFn res.2.1.1.step).take (r - 1) ++ List.ofFn res.2.2.1.step ++
        (List.ofFn res.2.1.1.step).drop (r - 1) := by
  intro res; conv_lhs => rw [((prPsEquiv n r s hr hs hn).symm_apply_apply P).symm]
  exact prPsEquiv_symm_apply_steps n r s hr hs hn res.1 res.2.1 res.2.2

/-- For `r = 3`, `s = 4`, `n = 13`, and
$P = u h u h h d h h d u d u d \in \mathcal{T}_{13,6}$, the maximal-Motzkin-subpath
decomposition produces $P_r = u h d u d u d \in \mathcal{T}_{7,3}$ and
$P_s = u h h d h h \in \mathcal{T}_{6,4}$. -/
theorem exBreakM :
    ∃ (P : MotzkinBallotPath 13 6) (Pr : MotzkinBallotPath 7 3) (Ps : MotzkinBallotPath 6 4),
      List.ofFn P.1.step =
        [.up, .level, .up, .level, .level, .down, .level, .level, .down, .up, .down, .up, .down] ∧
      List.ofFn Pr.1.step = [.up, .level, .down, .up, .down, .up, .down] ∧
      List.ofFn Ps.1.step = [.up, .level, .level, .down, .level, .level] ∧
      prPsEquiv 13 3 4 (by decide) (by decide) (by decide) P = ⟨⟨7, by decide⟩, Pr, Ps⟩ := by
  let Pr : MotzkinBallotPath 7 3 :=
    ofBallotList [.up, .level, .down, .up, .down, .up, .down] (by decide) (by decide) (by decide)
  let Ps : MotzkinBallotPath 6 4 :=
    ofBallotList [.up, .level, .level, .down, .level, .level] (by decide) (by decide) (by decide)
  let P : MotzkinBallotPath 13 6 :=
    (prPsEquiv 13 3 4 (by decide) (by decide) (by decide)).symm ⟨⟨7, by decide⟩, Pr, Ps⟩
  have hPr : List.ofFn Pr.1.step = [.up, .level, .down, .up, .down, .up, .down] :=
    list_ofFn_ofBallotList _ _ _ _
  have hPs : List.ofFn Ps.1.step = [.up, .level, .level, .down, .level, .level] :=
    list_ofFn_ofBallotList _ _ _ _
  exact ⟨P, Pr, Ps, by rw [prPsEquiv_symm_apply_steps, hPr, hPs]; decide, hPr, hPs,
    (prPsEquiv 13 3 4 (by decide) (by decide) (by decide)).apply_symm_apply _⟩

end Papers.arxiv_2205_09686
