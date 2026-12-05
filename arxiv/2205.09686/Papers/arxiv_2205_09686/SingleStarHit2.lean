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
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinBallot
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.SingleStarObs
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps

/-!
# Two-Return Single-Star Dyck Paths and Shared Enumeration Helpers

Shared list, ballot-path, and occurrence-index helpers together with the bijection and enumeration
for two-return single-star Dyck paths in $\mathcal{D}_n^{r,s}$, including the semilength-$15$
worked example.

## Main declarations

- `ballotPathEquivList`, `ofBallotList`: list/path bridges for `MotzkinBallotPath`.
- `obsRS_bounds_of_singleStar`: bounds `r + s ≤ n` and `r + s + 2 ≤ n` for one-return paths.
- `rSHit2Equiv`, `rSHit2`, `rSHit2_lt`, `motzkinBallot_rSHit2_eq_zero`: bijection and counts
  for two-return paths in $\mathcal{D}_n^{r,s}$.
- `example_RSHit2_n15`: verification of the semilength-$15$ two-return example.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:456–479` (`Lemma \ref{RSHit2}`, Example 3.8): `rSHit2Equiv`, `rSHit2`, `rSHit2_lt`,
  `example_RSHit2_n15`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### List, ballot-path, and occurrence-index helpers -/

private lemma pairwise_lt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).mpr (by simp)
  | x :: _, [], _, _, h => by simpa using (h x).mp (by simp)
  | x :: xs, y :: ys, h1, h2, h => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp h1
    obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with rfl | hmem
      · rfl
      · rcases List.mem_cons.mp ((h y).mpr (by simp)) with rfl | hmem'
        · rfl
        · have := hy_lt x hmem; have := hx_lt y hmem'; omega
    subst hxy; congr 1
    refine pairwise_lt_eq_of_mem_iff hxs hys fun z ↦ ?_
    have hz := h z; simp only [List.mem_cons] at hz
    exact ⟨fun hzx ↦ (hz.mp (Or.inr hzx)).resolve_left (ne_of_gt (hx_lt z hzx)),
      fun hzy ↦ (hz.mpr (Or.inr hzy)).resolve_left (ne_of_gt (hy_lt z hzy))⟩

theorem motzkinStepToStar_ne_star (c : Combinatorics.MotzkinStep) :
    motzkinStepToStar c ≠ .star := by
  cases c <;> simp

theorem count_star_map_motzkinStepToStar :
    ∀ w : List Combinatorics.MotzkinStep, (w.map motzkinStepToStar).count .star = 0
  | [] => by simp
  | s :: ws => by
    simpa [motzkinStepToStar_ne_star s] using count_star_map_motzkinStepToStar ws

theorem count_map_motzkinStepToStar (w : List Combinatorics.MotzkinStep)
    (s : Combinatorics.MotzkinStep) :
    (w.map motzkinStepToStar).count (motzkinStepToStar s) = w.count s := by
  rw [← eraseStars_map_motzkinStepToStar w]
  induction w with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, eraseStars_cons_motzkin, List.count_cons]
    have hbeq : (motzkinStepToStar a == motzkinStepToStar s) = (a == s) := by
      cases a <;> cases s <;> simp
    rw [hbeq, ih]

theorem countP_pu_map_motzkinStepToStar (w : List Combinatorics.MotzkinStep) :
    (w.map motzkinStepToStar).countP (fun c ↦ c == .up || c == .star) = w.count .up := by
  rw [← count_add_star .up (by decide), count_star_map_motzkinStepToStar, add_zero,
    ← motzkinStepToStar_up, count_map_motzkinStepToStar]

theorem countP_pd_map_motzkinStepToStar (w : List Combinatorics.MotzkinStep) :
    (w.map motzkinStepToStar).countP (fun c ↦ c == .down || c == .star) = w.count .down := by
  rw [← count_add_star .down (by decide), count_star_map_motzkinStepToStar, add_zero,
    ← motzkinStepToStar_down, count_map_motzkinStepToStar]

theorem starIndices_eq_singleton_of_count_star_one {w : List StarMotzkinStep}
    (hstar : w.count .star = 1) :
    ∃ k < w.length, starIndices w = [k] ∧ w[k]? = some .star ∧
      (w.take k).count .star = 0 ∧ (w.drop (k + 1)).count .star = 0 ∧
      w = w.take k ++ [.star] ++ w.drop (k + 1) := by
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hstar])
  have hmem : w[k]? = some .star := (mem_starIndices_iff w k).mp (by simp [hk])
  have hlt : k < w.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hget : w[k]'hlt = .star := (List.getElem?_eq_some_iff.mp hmem).2
  have hsp : w = w.take k ++ [.star] ++ w.drop (k + 1) := by
    calc w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
      _ = w.take k ++ (w[k]'hlt :: w.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hlt]
      _ = w.take k ++ [.star] ++ w.drop (k + 1) := by simp [hget]
  have hcs := congrArg (List.count .star) hsp
  simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, hstar] at hcs
  exact ⟨k, hlt, hk, hmem, by omega, by omega, hsp⟩

theorem starIndices_append_singleton_star {a b : List StarMotzkinStep}
    (ha : a.count .star = 0) (hb : b.count .star = 0) :
    starIndices (a ++ [.star] ++ b) = [a.length] := by
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun j ↦ ?_
  rw [mem_starIndices_iff, List.mem_singleton]
  constructor
  · intro hj
    rcases lt_trichotomy j a.length with hjlt | rfl | hjgt
    · rw [List.append_assoc, List.getElem?_append_left hjlt,
        List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj
      have hmem : .star ∈ a := hj ▸ List.getElem_mem hjlt
      exact absurd (List.count_pos_iff.mpr hmem) (by omega)
    · rfl
    · have hlen_ab : (a ++ [StarMotzkinStep.star]).length ≤ j := by simp; omega
      rw [List.getElem?_append_right hlen_ab] at hj
      have hmem : .star ∈ b := List.mem_of_getElem? hj
      exact absurd (List.count_pos_iff.mpr hmem) (by omega)
  · rintro rfl
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    simp

theorem nthIndex_append_left {α : Type*} {p : α → Bool} {a b : List α} {m idx : ℕ}
    (h : nthIndex p a m = some idx) : nthIndex p (a ++ b) m = some idx := by
  obtain ⟨hlt, hp, hcnt⟩ := (nthIndex_eq_some_iff p a m idx).mp h
  rw [nthIndex_eq_some_iff]
  exact ⟨Nat.lt_of_lt_of_le hlt (by simp), by simpa [List.getElem_append_left hlt] using hp,
    by simpa [List.take_append_of_le_length hlt.le] using hcnt⟩

theorem nthIndex_append_cons {α : Type*} {p : α → Bool} (a : List α) {c : α}
    (b : List α) (hc : p c = true) :
    nthIndex p (a ++ [c] ++ b) (a.countP p) = some a.length := by
  rw [nthIndex_eq_some_iff, List.append_assoc]
  have hlt : a.length < (a ++ ([c] ++ b)).length := by simp
  refine ⟨hlt, ?_, ?_⟩
  · simpa [List.getElem_append_right le_rfl] using hc
  · rw [List.take_left']; rfl

theorem nthIndex_append_right {α : Type*} {p : α → Bool} (a b : List α) {m idx : ℕ}
    (h : nthIndex p b m = some idx) :
    nthIndex p (a ++ b) (a.countP p + m) = some (a.length + idx) := by
  obtain ⟨hlt, hp, hcnt⟩ := (nthIndex_eq_some_iff p b m idx).mp h
  rw [nthIndex_eq_some_iff]
  have hlt' : a.length + idx < (a ++ b).length := by simp; omega
  refine ⟨hlt', ?_, ?_⟩
  · simpa [List.getElem_append_right le_rfl] using hp
  · rw [List.take_add, List.take_left, List.drop_left, List.countP_append, hcnt]

private lemma starMotzkinOfDyck_dyckOfStarMotzkin {n : ℕ} (hn : 1 ≤ n)
    (M : StarMotzkinWord (n - 1)) :
    starMotzkinOfDyck hn (dyckOfStarMotzkin hn M) = M := by
  rw [← starMotzkinEquivDyck_apply n hn M, ← starMotzkinEquivDyck_symm_apply n hn]
  exact (starMotzkinEquivDyck n hn).symm_apply_apply M

private lemma dyckOfStarMotzkin_starMotzkinOfDyck {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    dyckOfStarMotzkin hn (starMotzkinOfDyck hn D) = D := by
  rw [← starMotzkinEquivDyck_symm_apply n hn D, ← starMotzkinEquivDyck_apply n hn]
  exact (starMotzkinEquivDyck n hn).apply_symm_apply D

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

/-- Equivalence between `MotzkinBallotPath n k` and list-represented Motzkin ballot words. -/
def ballotPathEquivList (n k : ℕ) :
    MotzkinBallotPath n k ≃ { M : MotzkinListWord n // IsMotzkinBallotList n k M.1 } :=
  ((motzkinListEquivMotzkinPath n).subtypeEquiv
    (fun w ↦ (isMotzkinBallot_motzkinListEquivMotzkinPath_iff w).symm)).symm

theorem ballotPathEquivList_apply_val {n k : ℕ} (P : MotzkinBallotPath n k) :
    ((ballotPathEquivList n k P).1).1 = List.ofFn P.1.step := by
  unfold ballotPathEquivList; exact motzkinListEquivMotzkinPath_symm_apply_toList n P.1

theorem ballotPathEquivList_symm_steps {n k : ℕ}
    (M : { M : MotzkinListWord n // IsMotzkinBallotList n k M.1 }) :
    List.ofFn (((ballotPathEquivList n k).symm M).1).step = M.1.1 := by
  unfold ballotPathEquivList
  refine List.ext_getElem (by rw [List.length_ofFn, M.1.2.1]) fun j hj1 _ ↦ ?_
  rw [List.getElem_ofFn]
  exact step_motzkinListEquivMotzkinPath n M.1 ⟨j, by rw [List.length_ofFn] at hj1; exact hj1⟩

/-- Construct a `MotzkinBallotPath n k` from a verified list of Motzkin steps. -/
def ofBallotList {n k : ℕ} (w : List Combinatorics.MotzkinStep)
    (hw : w.length = n) (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList n k w) :
    MotzkinBallotPath n k :=
  (ballotPathEquivList n k).symm ⟨⟨w, hw, hm⟩, hb⟩

theorem list_ofFn_ofBallotList {n k : ℕ} (w : List Combinatorics.MotzkinStep)
    (hw : w.length = n) (hm : IsMotzkinStepList w) (hb : IsMotzkinBallotList n k w) :
    List.ofFn (ofBallotList w hw hm hb).1.step = w := by
  unfold ofBallotList; exact ballotPathEquivList_symm_steps ⟨⟨w, hw, hm⟩, hb⟩

theorem reverseMotzkinBallotEquiv_symm_steps {n k : ℕ} (hk : 1 ≤ k)
    (M : { M : MotzkinListWord n // IsReverseMotzkinBallotList n k M.1 }) :
    List.ofFn (((reverseMotzkinBallotEquiv n k hk).symm M).1).step =
      reverseMotzkinList M.1.1 := by
  refine List.ext_getElem (by rw [List.length_ofFn, length_reverseMotzkinList, M.1.2.1])
    fun j hj1 _ ↦ ?_
  rw [List.getElem_ofFn]
  exact reverseMotzkinBallotEquiv_symm_apply_step n k hk M
    ⟨j, by rw [List.length_ofFn] at hj1; exact hj1⟩

theorem ballot_len_ge_pred {n k : ℕ} (P : MotzkinBallotPath n k) : k - 1 ≤ n := by
  rcases ((isMotzkinBallot_iff n k P.1).mp P.2).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem ballot_one_len_zero {n : ℕ} (P : MotzkinBallotPath n 1) : n = 0 := by
  by_contra hn0
  rcases ((isMotzkinBallot_iff n 1 P.1).mp P.2).2 with ⟨h, _⟩ | ⟨_, _, hlt, hdown⟩
  · omega
  · have h0 := P.1.nextHeight?_height_castSucc ⟨0, by omega⟩
    rw [show (⟨0, by omega⟩ : Fin n).castSucc = 0 from Fin.ext rfl, P.1.height_zero] at h0
    simp only [Nat.sub_self] at hdown
    rw [show (⟨0, by omega⟩ : Fin n) = ⟨0, hlt⟩ from rfl, hdown,
      Combinatorics.MotzkinStep.nextHeight?_down_zero] at h0
    cases h0

theorem prPs_split_len_le {n r s l : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s - 2 ≤ n)
    (hl : r - 1 ≤ l ∧ l ≤ n - s + 1) (Pr : MotzkinBallotPath l r)
    (Ps : MotzkinBallotPath (n - l) s) : l + (s - 1) ≤ n := by
  have hps := ballot_len_ge_pred Ps
  rcases le_or_gt s n with _ | _
  · omega
  · have hr1 : r = 1 := by omega
    have hl0 := ballot_one_len_zero (hr1 ▸ Pr); omega

theorem isMotzkinStepList_of_all_level {w : List Combinatorics.MotzkinStep}
    (hall : ∀ c ∈ w, c = .level) : IsMotzkinStepList w := by
  have hu : w.count .up = 0 := List.count_eq_zero.mpr fun h ↦ by cases hall .up h
  have hd : w.count .down = 0 := List.count_eq_zero.mpr fun h ↦ by cases hall .down h
  rw [isMotzkinStepList_iff]; refine ⟨fun k _ ↦ ?_, by omega⟩
  have hdk : (w.take k).count .down = 0 :=
    List.count_eq_zero.mpr fun h ↦ by cases hall .down (List.mem_of_mem_take h)
  omega

theorem isReverseMotzkinBallotList_of_nthIndex {l r : ℕ} (hr : 1 ≤ r)
    {w : List Combinatorics.MotzkinStep} (hw : w.length = l) (hm : IsMotzkinStepList w)
    (hz : w.count .up = 0 → l = r - 1)
    (hnz : 0 < w.count .up →
      ∃ idx, nthIndex (· == .up) (w.map motzkinStepToStar) (w.count .up - 1) = some idx ∧
        idx + r = l) :
    IsReverseMotzkinBallotList l r w := by
  rw [isReverseMotzkinBallotList_iff l r w hw]; refine ⟨hr, ?_⟩
  by_cases h0 : w.count .up = 0
  · refine Or.inl ⟨hz h0, fun c hc ↦ ?_⟩
    have hbal := ((isMotzkinStepList_iff w).mp hm).2
    cases c with
    | up => exact absurd hc (List.count_eq_zero.mp h0)
    | level => rfl
    | down => exact absurd hc (List.count_eq_zero.mp (by omega))
  · have hpos : 0 < w.count .up := Nat.pos_of_ne_zero h0
    obtain ⟨idx, hidx, hsum⟩ := hnz hpos
    obtain ⟨hlt, hup, hcnt⟩ := (nthIndex_eq_some_iff _ _ _ _).mp hidx
    rw [List.length_map, hw] at hlt
    have heq : idx = l - r := by omega
    subst heq
    have hw_get : w[l - r]? = some .up := by
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
      rw [List.getElem_map] at hup
      cases hs : w[l - r] <;> simp_all
    refine Or.inr ⟨by omega, hw_get, fun j hj ↦ ?_⟩
    by_cases hjl : j < l
    · rw [List.getElem?_eq_getElem (by omega)]
      intro hc; rw [Option.some.injEq] at hc
      have hdrop : (w.drop (l - r + 1)).count .up = 0 := by
        have hsp := congrArg (List.count .up) (List.take_append_drop (l - r + 1) w)
        rw [List.count_append, List.take_add_one, List.getElem?_eq_getElem (by omega),
          Option.toList_some, List.count_append, List.count_singleton] at hsp
        have htc : (w.take (l - r)).count .up = w.count .up - 1 := by
          rw [← count_map_motzkinStepToStar _ .up, motzkinStepToStar_up, List.map_take]
          simpa [List.count_eq_countP] using hcnt
        have hwg : w[l - r]'(by omega) = .up :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hw_get])
        rw [htc, hwg] at hsp; simp only [beq_self_eq_true, ↓reduceIte] at hsp; omega
      have hmem : .up ∈ w.drop (l - r + 1) := by
        rw [← hc]
        have hgd : (w.drop (l - r + 1))[j - (l - r + 1)]'(by simp [hw]; omega) =
            w[j]'(by omega) := by
          simp [List.getElem_drop, Nat.add_sub_of_le hj]
        rw [← hgd]; exact List.getElem_mem (by simp [hw]; omega)
      exact absurd (List.count_pos_iff.mpr hmem) (by omega)
    · rw [List.getElem?_eq_none (by omega)]; simp

theorem isMotzkinBallotList_of_nthIndex {l s : ℕ} (hs : 1 ≤ s)
    {w : List Combinatorics.MotzkinStep} (hw : w.length = l) (hm : IsMotzkinStepList w)
    (hz : w.count .down = 0 → l = s - 1)
    (hnz : 0 < w.count .down →
      nthIndex (· == .down) (w.map motzkinStepToStar) 0 = some (s - 1) ∧ s - 1 < l) :
    IsMotzkinBallotList l s w := by
  rw [isMotzkinBallotList_iff]; refine ⟨hs, ?_⟩
  by_cases h0 : w.count .down = 0
  · refine Or.inl ⟨hz h0, fun c hc ↦ ?_⟩
    have hbal := ((isMotzkinStepList_iff w).mp hm).2
    cases c with
    | up => exact absurd hc (List.count_eq_zero.mp (by omega))
    | level => rfl
    | down => exact absurd hc (List.count_eq_zero.mp h0)
  · have hpos : 0 < w.count .down := Nat.pos_of_ne_zero h0
    obtain ⟨hidx, hslt⟩ := hnz hpos
    obtain ⟨hlt, hd, hcnt⟩ := (nthIndex_eq_some_iff _ _ _ _).mp hidx
    rw [List.length_map, hw] at hlt
    have hw_get : w[s - 1]? = some .down := by
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
      rw [List.getElem_map] at hd
      cases hc : w[s - 1] <;> simp_all
    refine Or.inr ⟨by omega, fun j hj ↦ ?_, hw_get⟩
    rw [List.getElem?_eq_getElem (by omega)]
    intro hc; rw [Option.some.injEq] at hc
    have htc : (w.take (s - 1)).count .down = 0 := by
      rw [← count_map_motzkinStepToStar (w.take (s - 1)) .down, motzkinStepToStar_down,
        List.map_take]
      simpa [List.count_eq_countP] using hcnt
    have hmem : .down ∈ w.take (s - 1) := by
      rw [← hc]
      have hj_take : j < (w.take (s - 1)).length := by simp [hw]; omega
      have hgt : (w.take (s - 1))[j]'hj_take = w[j]'(by omega) := List.getElem_take
      rw [← hgt]; exact List.getElem_mem hj_take
    exact absurd (List.count_pos_iff.mpr hmem) (by omega)

theorem obsRS_bounds_of_singleStar {n r s : ℕ} (D : dyckSingleStar n r s) :
    r + s ≤ n ∧ (returnsCount D.1 = 1 → r + s + 2 ≤ n) := by
  have hn := D.2.one_le_n
  have hss := (isDyckSingleStar_iff n r s D.1).mp D.2
  set w := (starMotzkinOfDyck hn D.1).1
  have hstar : w.count .star = 1 := hss.2.1
  obtain ⟨k, hklt, hk_eq, _, hstar0, _, _⟩ :=
    starIndices_eq_singleton_of_count_star_one hstar
  have hklt' : k < n - 1 := by rwa [(starMotzkinOfDyck hn D.1).2.1] at hklt
  have h0 : (starIndices w)[0]? = some k := by simp [hk_eq]
  have hx_eq : xStat hn D.1 = (w.take k).count .up := by
    rw [xStat_def, countBeforeStar_of_getElem? h0]
  have hy_eq : yStat hn D.1 = (w.take k).count .down := by
    rw [yStat_def, countBeforeStar_of_getElem? h0]
  have hyx : yStat hn D.1 ≤ xStat hn D.1 := yStat_le_xStat hn D.1
  obtain ⟨⟨p₁, p₂, hp1, hp2, hy0⟩, ⟨q₁, hq1, hq2, hxeq⟩⟩ := obsRS_repaired D
  change oneIndexedPos? (fun c ↦ c == .up || c == .star) w (yStat hn D.1 + 1) = some p₁ at hp1
  change 0 < yStat hn D.1 → oneIndexedPos? (· == .up) w (yStat hn D.1) = some p₂ ∧
    p₁ = p₂ + r at hp2
  change yStat hn D.1 = 0 → p₁ = r at hy0
  change oneIndexedPos? (fun c ↦ c == .down || c == .star) w (xStat hn D.1 + 1) = some q₁ at hq1
  change xStat hn D.1 < w.count .down → ∃ q₂,
    oneIndexedPos? (fun c ↦ c == .down || c == .star) w (xStat hn D.1 + 2) = some q₂ ∧
      q₂ = q₁ + s at hq2
  change xStat hn D.1 = w.count .down → q₁ + s = n at hxeq
  obtain ⟨_, hp1_pos, hp1_lt, _, hp1_cnt⟩ := (oneIndexedPos?_eq_some_iff _ _ _ _).mp hp1
  obtain ⟨_, hq1_pos, hq1_lt, hq1_pd, hq1_cnt⟩ := (oneIndexedPos?_eq_some_iff _ _ _ _).mp hq1
  have hr_le_p1 : r ≤ p₁ := by
    by_cases hy : yStat hn D.1 = 0
    · rw [hy0 hy]
    · obtain ⟨h1p2, _⟩ := hp2 (Nat.pos_of_ne_zero hy)
      obtain ⟨_, hp2_pos, _⟩ := (oneIndexedPos?_eq_some_iff _ _ _ _).mp h1p2; omega
  have hp1_le : p₁ ≤ k + 1 := by
    by_contra hgt
    have hsp := congrArg (List.countP (fun c ↦ c == .up || c == .star))
      (List.take_append_drop (k + 1) (w.take (p₁ - 1)))
    rw [List.take_take, min_eq_left (by omega), List.countP_append,
      List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.countP_append]
      at hsp
    have hget : w[k]'hklt = .star := by
      have := (mem_starIndices_iff w k).mp (by simp [hk_eq])
      exact Option.some.inj ((List.getElem?_eq_some_iff.mp this).2 ▸ rfl)
    rw [hget, List.countP_singleton, ← count_add_star .up (by decide), hstar0, add_zero,
      ← hx_eq] at hsp
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hsp
    omega
  have hp1_lt_of : yStat hn D.1 < xStat hn D.1 → p₁ ≤ k := fun hlt ↦ by
    by_contra hgt
    have hsp := congrArg (List.countP (fun c ↦ c == .up || c == .star))
      (List.take_append_drop k (w.take (p₁ - 1)))
    rw [List.take_take, min_eq_left (by omega), List.countP_append,
      ← count_add_star .up (by decide), hstar0, add_zero, ← hx_eq] at hsp
    omega
  have hq1_ge : k + 1 ≤ q₁ := by
    by_contra hlt
    have hq1_k : q₁ - 1 < k := by omega
    have h2 : (w.take k).countP (fun c ↦ c == .down || c == .star) = yStat hn D.1 := by
      rw [← count_add_star .down (by decide), hstar0, add_zero, ← hy_eq]
    have hsp := congrArg (List.countP (fun c ↦ c == .down || c == .star))
      (List.take_append_drop (q₁ - 1) (w.take k))
    rw [List.take_take, min_eq_left hq1_k.le, List.countP_append, hq1_cnt, h2] at hsp
    have h0_lt : 0 < ((w.take k).drop (q₁ - 1)).length := by
      rw [List.length_drop, List.length_take_of_le hklt.le]; omega
    have helem : ((w.take k).drop (q₁ - 1))[0]'h0_lt = w[q₁ - 1]'hq1_lt := by
      rw [List.getElem_drop]; simp only [Nat.add_zero, List.getElem_take]
    have hmem : w[q₁ - 1]'hq1_lt ∈ (w.take k).drop (q₁ - 1) :=
      helem ▸ List.getElem_mem h0_lt
    have hpos : 0 < ((w.take k).drop (q₁ - 1)).countP (fun c ↦ c == .down || c == .star) :=
      List.countP_pos_iff.mpr ⟨w[q₁ - 1]'hq1_lt, hmem, hq1_pd⟩
    clear * - hyx hpos hsp; omega
  have hq1_gt_of : yStat hn D.1 < xStat hn D.1 → k + 2 ≤ q₁ := fun hlt ↦ by
    have hne : q₁ - 1 ≠ k := fun heq ↦ by
      rw [heq, ← count_add_star .down (by decide), hstar0, add_zero, ← hy_eq] at hq1_cnt
      omega
    omega
  have hqs_le : q₁ + s ≤ n := by
    have hx_le_d : xStat hn D.1 ≤ w.count .down := by
      have hbal := ((isMotzkinStepList_iff _).mp
        ((isStarMotzkinList_iff _).mp (starMotzkinOfDyck hn D.1).2.2)).2
      rw [count_eraseStars_up, count_eraseStars_down] at hbal
      change w.count .up = w.count .down at hbal
      have hsp := congrArg (List.count .up) (List.take_append_drop k w)
      rw [List.count_append] at hsp
      rw [hx_eq]; clear * - hbal hsp; omega
    rcases lt_or_eq_of_le hx_le_d with hlt | heq
    · obtain ⟨q₂, hq2', hsum⟩ := hq2 hlt
      obtain ⟨_, _, hq2_lt, _⟩ := (oneIndexedPos?_eq_some_iff _ _ _ _).mp hq2'
      rw [(starMotzkinOfDyck hn D.1).2.1] at hq2_lt
      clear * - hsum hq2_lt hq1_pos; omega
    · rw [hxeq heq]
  refine ⟨by clear * - hr_le_p1 hp1_le hq1_ge hqs_le; omega, fun hret ↦ ?_⟩
  have hlt := (returnsCount_eq_one_iff_yStat_lt_xStat hn D.1 hstar).mp hret
  have hp1' := hp1_lt_of hlt
  have hq1' := hq1_gt_of hlt
  clear * - hr_le_p1 hp1' hq1' hqs_le; omega

theorem heq_prod_of_steps {n r s : ℕ} {l₁ l₂ : { l : ℕ // r - 1 ≤ l ∧ l ≤ n - s + 1 }}
    (hl : l₁.1 = l₂.1) {Pr₁ : MotzkinBallotPath l₁.1 r} {Ps₁ : MotzkinBallotPath (n - l₁.1) s}
    {Pr₂ : MotzkinBallotPath l₂.1 r} {Ps₂ : MotzkinBallotPath (n - l₂.1) s}
    (hPr : List.ofFn Pr₁.1.step = List.ofFn Pr₂.1.step)
    (hPs : List.ofFn Ps₁.1.step = List.ofFn Ps₂.1.step) : HEq (Pr₁, Ps₁) (Pr₂, Ps₂) := by
  have hle : l₁ = l₂ := Subtype.ext hl; subst hle
  refine heq_of_eq (Prod.ext ?_ ?_) <;>
    (apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext i)
  · simpa using congrArg (·[i.1]?) hPr
  · simpa using congrArg (·[i.1]?) hPs

/-- Extensionality for dependent ballot-path split pairs `(l, Pr, Ps)` via step lists. -/
theorem sigma_ballot_eq {m r s : ℕ}
    {x y : Σ l : { l : ℕ // r - 1 ≤ l ∧ l ≤ m - s + 1 },
      MotzkinBallotPath l.1 r × MotzkinBallotPath (m - l.1) s}
    (hl : x.1.1 = y.1.1)
    (hPr : List.ofFn x.2.1.1.step = List.ofFn y.2.1.1.step)
    (hPs : List.ofFn x.2.2.1.step = List.ofFn y.2.2.1.step) : x = y := by
  rcases x with ⟨⟨lx, hlx⟩, Prx, Psx⟩
  rcases y with ⟨⟨ly, hly⟩, Pry, Psy⟩
  dsimp only at hl hPr hPs
  subst hl
  congr 1
  refine Prod.ext ?_ ?_ <;> apply Subtype.ext <;>
    apply Combinatorics.MotzkinPath.step_injective <;> funext i
  · simpa using congrArg (·[i.1]?) hPr
  · simpa using congrArg (·[i.1]?) hPs

/-! ### Two-return single-star Dyck paths -/

private lemma rSHit2_fwd_ballots {n r s k : ℕ} (hn1 : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (D : dyckSingleStar n r s) (hret : returnsCount D.1 = 2)
    (hk_lt : k < (starMotzkinOfDyck hn1 D.1).1.length)
    (hk_eq : starIndices (starMotzkinOfDyck hn1 D.1).1 = [k]) :
    let w := (starMotzkinOfDyck hn1 D.1).1
    let m1 := eraseStars (w.take k)
    let m2 := eraseStars (w.drop (k + 1))
    (m1.length = k ∧ IsMotzkinStepList m1 ∧ IsReverseMotzkinBallotList k r m1) ∧
    (m2.length = n - 2 - k ∧ IsMotzkinStepList m2 ∧ IsMotzkinBallotList (n - 2 - k) s m2) ∧
    r - 1 ≤ k ∧ k ≤ n - 2 - s + 1 := by
  have hss := (isDyckSingleStar_iff n r s D.1).mp D.2
  set w := (starMotzkinOfDyck hn1 D.1).1
  have hstar : w.count .star = 1 := hss.2.1
  set m1 := eraseStars (w.take k)
  set m2 := eraseStars (w.drop (k + 1))
  have hlenw : w.length = n - 1 := (starMotzkinOfDyck hn1 D.1).2.1
  have hk_lt' : k < n - 1 := by omega
  have hmem : w[k]? = some .star := (mem_starIndices_iff w k).mp (by simp [hk_eq])
  have hget : w[k]'hk_lt = .star := Option.some.inj ((List.getElem?_eq_some_iff.mp hmem).2 ▸ rfl)
  have hsp : w = w.take k ++ [.star] ++ w.drop (k + 1) := by
    calc w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
      _ = w.take k ++ (w[k]'hk_lt :: w.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hk_lt]
      _ = w.take k ++ [.star] ++ w.drop (k + 1) := by simp [hget]
  have hcs := congrArg (List.count .star) hsp
  simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, hstar] at hcs
  have hcs1 : (w.take k).count .star = 0 := by omega
  have hcs2 : (w.drop (k + 1)).count .star = 0 := by omega
  obtain ⟨hm1_map, hm1_len'⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs1
  obtain ⟨hm2_map, hm2_len'⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs2
  have hm1_len : m1.length = k := by rw [hm1_len', List.length_take_of_le hk_lt.le]
  have hm2_len : m2.length = n - 2 - k := by rw [hm2_len', List.length_drop, hlenw]; omega
  have hxy : (w.take k).count .up = (w.take k).count .down := by
    have hxy' := (returnsCount_eq_two_iff_xStat_eq_yStat hn1 D.1 hstar).mp hret
    have h0 : (starIndices w)[0]? = some k := by simp [hk_eq]
    rwa [xStat_def, yStat_def, countBeforeStar_of_getElem? h0, countBeforeStar_of_getElem? h0]
      at hxy'
  have hm1_m : IsMotzkinStepList m1 := (isStarMotzkinList_iff _).mp
    (isStarMotzkinList_take_of_balanced (starMotzkinOfDyck hn1 D.1).2.2 hxy)
  have hm2_m : IsMotzkinStepList m2 := (isStarMotzkinList_iff _).mp
    (isStarMotzkinList_drop_succ_of_star_balanced (starMotzkinOfDyck hn1 D.1).2.2 hmem hxy)
  have hw_eq : w = m1.map motzkinStepToStar ++ [.star] ++ m2.map motzkinStepToStar := by
    conv_lhs => rw [hsp, ← hm1_map, ← hm2_map]
  have hm1_star_len : (m1.map motzkinStepToStar).length = k := by simp [hm1_len]
  have hD_eq : dyckOfStarMotzkin hn1 (starMotzkinOfDyck hn1 D.1) = D.1 :=
    dyckOfStarMotzkin_starMotzkinOfDyck hn1 D.1
  have hobs := (isDyckSingleStar_iff_starMotzkin hn1 (starMotzkinOfDyck hn1 D.1) hstar hk_eq).mp
    (by rw [hD_eq]; exact D.2)
  change (∃ p₁, oneIndexedPos? (fun c ↦ c == .up || c == .star) w _ = some p₁ ∧ _) ∧
    (∃ q₁, oneIndexedPos? (fun c ↦ c == .down || c == .star) w _ = some q₁ ∧ _) at hobs
  obtain ⟨⟨p₁, hp1, hy0, hypos⟩, ⟨q₁, hq1, hxlt, hxeq⟩⟩ := hobs
  have hm1_u : m1.count .up = (w.take k).count .up := by
    rw [← count_map_motzkinStepToStar _ .up, motzkinStepToStar_up, hm1_map]
  have hm1_d : m1.count .down = (w.take k).count .down := by
    rw [← count_map_motzkinStepToStar _ .down, motzkinStepToStar_down, hm1_map]
  have hm2_d : m2.count .down = (w.drop (k + 1)).count .down := by
    rw [← count_map_motzkinStepToStar _ .down, motzkinStepToStar_down, hm2_map]
  have hp1_eq : p₁ = k + 1 := by
    have hnth : nthIndex (fun c ↦ c == .up || c == .star) w ((w.take k).count .down) = some k := by
      have hcnt : (m1.map motzkinStepToStar).countP (fun c ↦ c == .up || c == .star) =
          (w.take k).count .down := by
        rw [countP_pu_map_motzkinStepToStar, hm1_u, hxy]
      rw [← hcnt, hw_eq]
      simpa [hm1_star_len] using
        nthIndex_append_cons (m1.map motzkinStepToStar) (m2.map motzkinStepToStar) (by decide)
    rw [oneIndexedPos?_succ, hnth, Option.map_some, Option.some.injEq] at hp1
    exact hp1.symm
  have hq1_eq : q₁ = k + 1 := by
    have hnth : nthIndex (fun c ↦ c == .down || c == .star) w ((w.take k).count .up) = some k := by
      have hcnt : (m1.map motzkinStepToStar).countP (fun c ↦ c == .down || c == .star) =
          (w.take k).count .up := by
        rw [countP_pd_map_motzkinStepToStar, hm1_d, hxy]
      rw [← hcnt, hw_eq]
      simpa [hm1_star_len] using
        nthIndex_append_cons (m1.map motzkinStepToStar) (m2.map motzkinStepToStar) (by decide)
    rw [oneIndexedPos?_succ, hnth, Option.map_some, Option.some.injEq] at hq1
    exact hq1.symm
  have hm1_rev : IsReverseMotzkinBallotList k r m1 := by
    refine isReverseMotzkinBallotList_of_nthIndex hr hm1_len hm1_m (fun h0 ↦ ?_) (fun hpos ↦ ?_)
    · have hyz : (w.take k).count .down = 0 := by omega
      have := hy0 hyz; omega
    · have hypos' : 0 < (w.take k).count .down := by omega
      obtain ⟨p₂, hp2, hsum⟩ := hypos hypos'
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hypos'
      rw [hj, oneIndexedPos?_succ, Option.map_eq_some_iff] at hp2
      obtain ⟨idx, hidx, hidx_eq⟩ := hp2
      have hnth1 : nthIndex (· == .up) (m1.map motzkinStepToStar) j = some idx := by
        have hlt_j : j < (m1.map motzkinStepToStar).countP (· == .up) := by
          rw [← List.count_eq_countP, ← motzkinStepToStar_up, count_map_motzkinStepToStar]
          omega
        cases h1 : nthIndex (· == .up) (m1.map motzkinStepToStar) j with
        | none => exact absurd ((nthIndex_eq_none_iff _ _ _).mp h1) (by omega)
        | some i =>
          have h1' : nthIndex (· == .up) w j = some i := by
            rw [hw_eq, List.append_assoc]; exact nthIndex_append_left h1
          rw [h1'] at hidx; exact Option.some.inj hidx ▸ rfl
      refine ⟨idx, ?_, by omega⟩
      rwa [show m1.count .up - 1 = j by omega]
  have hwd : w.count .down = (w.take k).count .up + m2.count .down := by
    have hsp2 := congrArg (List.count .down) hw_eq
    have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
    rw [List.count_append, List.count_append, hst, add_zero] at hsp2
    conv_rhs at hsp2 =>
      rw [← motzkinStepToStar_down, count_map_motzkinStepToStar, count_map_motzkinStepToStar,
        hm1_d, ← hxy]
    exact hsp2
  have hm2_b : IsMotzkinBallotList (n - 2 - k) s m2 := by
    refine isMotzkinBallotList_of_nthIndex hs hm2_len hm2_m (fun h0 ↦ ?_) (fun hpos ↦ ?_)
    · have heq := hxeq (by rw [hwd, h0, add_zero])
      clear * - heq hq1_eq hk_lt'; omega
    · obtain ⟨q₂, hq2, hsum⟩ := hxlt (by rw [hwd]; exact Nat.lt_add_of_pos_right hpos)
      have hcnt1 : (m1.map motzkinStepToStar ++ [StarMotzkinStep.star]).countP
          (fun c : StarMotzkinStep ↦ c == .down || c == .star) = (w.take k).count .up + 1 := by
        rw [List.countP_append, countP_pd_map_motzkinStepToStar, hm1_d, hxy]; rfl
      have hnth2 : ∃ idx, nthIndex (fun c ↦ c == .down || c == .star)
          (m2.map motzkinStepToStar) 0 = some idx ∧ k + 1 + idx = q₂ - 1 := by
        rw [oneIndexedPos?_succ, Option.map_eq_some_iff] at hq2
        obtain ⟨idx2, hidx2, hidx2_eq⟩ := hq2
        have hpos2 : 0 < (m2.map motzkinStepToStar).countP (fun c ↦ c == .down || c == .star) := by
          rw [countP_pd_map_motzkinStepToStar]; exact hpos
        cases h1 : nthIndex (fun c ↦ c == .down || c == .star) (m2.map motzkinStepToStar) 0 with
        | none => exact absurd ((nthIndex_eq_none_iff _ _ _).mp h1) (by omega)
        | some i =>
          have h1' := nthIndex_append_right (m1.map motzkinStepToStar ++ [.star])
            (m2.map motzkinStepToStar) h1
          rw [hcnt1, add_zero, ← hw_eq, hidx2, Option.some.injEq] at h1'
          refine ⟨i, rfl, ?_⟩
          simp only [List.length_append, List.length_singleton, hm1_star_len] at h1'; omega
      obtain ⟨idx, hidx, hid_eq⟩ := hnth2
      have hidx_eq : idx = s - 1 := by omega
      rw [hidx_eq] at hidx
      have hnth_d : nthIndex (· == .down) (m2.map motzkinStepToStar) 0 = some (s - 1) := by
        obtain ⟨hlt_i, hpd_i, hcnt_i⟩ := (nthIndex_eq_some_iff _ _ _ _).mp hidx
        rw [nthIndex_eq_some_iff]
        have hlt_m2 : s - 1 < (m2.map motzkinStepToStar).length := hlt_i
        have hne_s : (m2.map motzkinStepToStar)[s - 1]'hlt_m2 ≠ .star := by
          rw [List.getElem_map]; exact motzkinStepToStar_ne_star _
        have hstar_m2 : ((m2.map motzkinStepToStar).take (s - 1)).count .star = 0 := by
          rw [← List.map_take]; exact count_star_map_motzkinStepToStar _
        have hget_d : (m2.map motzkinStepToStar)[s - 1]'hlt_m2 = .down := by
          cases hc : (m2.map motzkinStepToStar)[s - 1]'hlt_m2
          · simp [hc] at hpd_i
          · simp [hc] at hpd_i
          · rfl
          · exact absurd hc hne_s
        refine ⟨hlt_i, by simp [hget_d], ?_⟩
        rw [← count_add_star .down (by decide), hstar_m2, add_zero] at hcnt_i
        simpa only [List.count_eq_countP] using hcnt_i
      refine ⟨hnth_d, ?_⟩
      have hlt_len : s - 1 < (m2.map motzkinStepToStar).length :=
        ((nthIndex_eq_some_iff _ _ _ _).mp hidx).1
      rw [List.length_map, hm2_len] at hlt_len; exact hlt_len
  have hrk : r - 1 ≤ k := by
    rw [isReverseMotzkinBallotList_iff k r m1 hm1_len] at hm1_rev
    rcases hm1_rev.2 with ⟨heq, _⟩ | ⟨hle, _⟩ <;> omega
  have hsk : s - 1 ≤ n - 2 - k := by
    rw [isMotzkinBallotList_iff] at hm2_b
    rcases hm2_b.2 with ⟨heq, _⟩ | ⟨hle, _⟩ <;> omega
  have hk_ub : k ≤ n - 2 - s + 1 := by
    clear * - hk_lt' hsk hs
    rcases eq_or_lt_of_le hs with rfl | hs2 <;> omega
  exact ⟨⟨hm1_len, hm1_m, hm1_rev⟩, ⟨hm2_len, hm2_m, hm2_b⟩, hrk, hk_ub⟩

private def splitStarWord {n k : ℕ} (hk_len : k + 1 + (n - 2 - k) = n - 1)
    {m1 m2 : List Combinatorics.MotzkinStep}
    (hm1_len : m1.length = k) (hm1_m : IsMotzkinStepList m1)
    (hm2_len : m2.length = n - 2 - k) (hm2_m : IsMotzkinStepList m2) :
    StarMotzkinWord (n - 1) :=
  ⟨m1.map motzkinStepToStar ++ [.star] ++ m2.map motzkinStepToStar,
    by simp only [List.length_append, List.length_singleton, List.length_map,
      hm1_len, hm2_len]; exact hk_len,
    by
      rw [isStarMotzkinList_iff, eraseStars_append, eraseStars_append,
        eraseStars_map_motzkinStepToStar, eraseStars_map_motzkinStepToStar]
      have h1 : eraseStars [.star] = [] := by simp [eraseStars_def]
      rw [h1, List.append_nil]; exact isMotzkinStepList_append hm1_m hm2_m⟩

private lemma rSHit2_inv_spec {n r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n)
    (hk_lt : k < n - 1) (hk_len : k + 1 + (n - 2 - k) = n - 1)
    {m1 m2 : List Combinatorics.MotzkinStep}
    (hm1_len : m1.length = k) (hm1_m : IsMotzkinStepList m1)
    (hm1_rev : IsReverseMotzkinBallotList k r m1)
    (hm2_len : m2.length = n - 2 - k) (hm2_m : IsMotzkinStepList m2)
    (hm2_b : IsMotzkinBallotList (n - 2 - k) s m2) :
    let M := splitStarWord hk_len hm1_len hm1_m hm2_len hm2_m
    IsDyckSingleStar n r s (dyckOfStarMotzkin (by omega) M) ∧
      returnsCount (dyckOfStarMotzkin (by omega) M) = 2 := by
  have hn1 : 1 ≤ n := by omega
  set M := splitStarWord hk_len hm1_len hm1_m hm2_len hm2_m
  set w := M.1
  have hw_eq : w = m1.map motzkinStepToStar ++ [.star] ++ m2.map motzkinStepToStar := rfl
  have hstar : w.count .star = 1 := by
    simp [hw_eq, List.count_append, count_star_map_motzkinStepToStar]
  have hsi : starIndices w = [k] := by
    have h1 := starIndices_append_singleton_star (count_star_map_motzkinStepToStar m1)
      (count_star_map_motzkinStepToStar m2)
    rw [List.length_map, hm1_len] at h1; exact h1
  have hm1_bal : m1.count .up = m1.count .down := ((isMotzkinStepList_iff m1).mp hm1_m).2
  have hm1_star_len : (m1.map motzkinStepToStar).length = k := by simp [hm1_len]
  have htake_k : w.take k = m1.map motzkinStepToStar := by
    rw [show w = m1.map motzkinStepToStar ++ ([.star] ++ m2.map motzkinStepToStar) from
      List.append_assoc _ _ _, List.take_left' hm1_star_len]
  have hxy : (w.take k).count .up = (w.take k).count .down := by
    rw [htake_k, ← motzkinStepToStar_up, ← motzkinStepToStar_down, count_map_motzkinStepToStar,
      count_map_motzkinStepToStar, hm1_bal]
  have hsym : starMotzkinOfDyck hn1 (dyckOfStarMotzkin hn1 M) = M :=
    starMotzkinOfDyck_dyckOfStarMotzkin hn1 M
  have hret : returnsCount (dyckOfStarMotzkin hn1 M) = 2 := by
    rw [returnsCount_eq_two_iff_xStat_eq_yStat hn1 _ (by rw [hsym]; exact hstar),
      xStat_def, yStat_def, hsym]
    have h0 : (starIndices w)[0]? = some k := by simp [hsi]
    rw [countBeforeStar_of_getElem? h0, countBeforeStar_of_getElem? h0]; exact hxy
  refine ⟨?_, hret⟩
  have his := isDyckSingleStar_iff_starMotzkin (r := r) (s := s) hn1 M hstar hsi
  dsimp only at his
  rw [his]
  have hx_eq : (w.take k).count .up = m1.count .up := by
    rw [htake_k, ← motzkinStepToStar_up, count_map_motzkinStepToStar]
  have hy_eq : (w.take k).count .down = m1.count .up := by rw [← hxy, hx_eq]
  have hp1_nth : nthIndex (fun c ↦ c == .up || c == .star) w ((w.take k).count .down) = some k := by
    rw [hy_eq, ← countP_pu_map_motzkinStepToStar m1]
    simpa [hw_eq, hm1_star_len] using
      nthIndex_append_cons (m1.map motzkinStepToStar) (m2.map motzkinStepToStar) (by decide)
  have hq1_nth : nthIndex (fun c ↦ c == .down || c == .star) w ((w.take k).count .up) = some k := by
    rw [hx_eq, hm1_bal, ← countP_pd_map_motzkinStepToStar m1]
    simpa [hw_eq, hm1_star_len] using
      nthIndex_append_cons (m1.map motzkinStepToStar) (m2.map motzkinStepToStar) (by decide)
  refine ⟨⟨k + 1, by rw [oneIndexedPos?_succ, hp1_nth]; simp, fun hy0 ↦ ?_, fun hy0 ↦ ?_⟩,
    ⟨k + 1, by rw [oneIndexedPos?_succ, hq1_nth]; simp, fun hxlt ↦ ?_, fun hxeq ↦ ?_⟩⟩
  · rw [hy_eq] at hy0
    rw [isReverseMotzkinBallotList_iff k r m1 hm1_len] at hm1_rev
    rcases hm1_rev.2 with ⟨heq, _⟩ | ⟨hle, hup, _⟩
    · omega
    · have hmem : .up ∈ m1 := by
        have hk' : k - r < m1.length := by omega
        rw [List.getElem?_eq_getElem hk', Option.some.injEq] at hup
        exact hup ▸ List.getElem_mem hk'
      exact absurd (List.count_pos_iff.mpr hmem) (by omega)
  · rw [hy_eq] at hy0
    rw [isReverseMotzkinBallotList_iff k r m1 hm1_len] at hm1_rev
    rcases hm1_rev.2 with ⟨heq, hall⟩ | ⟨hle, hup, hno⟩
    · have hmem : .up ∈ m1 := List.count_pos_iff.mp hy0
      cases hall .up hmem
    · have hk' : k - r < m1.length := by omega
      have hget : m1[k - r]'hk' = .up := Option.some.inj (by rw [← List.getElem?_eq_getElem, hup])
      have htake_u : (m1.take (k - r)).count .up = m1.count .up - 1 := by
        have hdrop : (m1.drop (k - r + 1)).count .up = 0 :=
          List.count_eq_zero.mpr fun hm ↦ by
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
            have hi' : k - r + 1 + i < m1.length := by simp at hi; omega
            have hget' : m1[k - r + 1 + i]'hi' = .up := by simpa using heq
            exact hno (k - r + 1 + i) (by omega) (by rw [List.getElem?_eq_getElem hi', hget'])
        have hsp := congrArg (List.count .up) (List.take_append_drop (k - r + 1) m1)
        rw [List.count_append, List.take_add_one, List.getElem?_eq_getElem hk',
          Option.toList_some, List.count_append, List.count_singleton, hget, hdrop] at hsp
        simp only [beq_self_eq_true, ↓reduceIte] at hsp; omega
      have hnth_m1 : nthIndex (· == .up) (m1.map motzkinStepToStar) (m1.count .up - 1) =
          some (k - r) := by
        rw [nthIndex_eq_some_iff]
        refine ⟨by simp [hk'], by simp [hget], ?_⟩
        rw [← List.map_take, ← List.count_eq_countP, ← motzkinStepToStar_up,
          count_map_motzkinStepToStar, htake_u]
      have hnth_w : nthIndex (· == .up) w (m1.count .up - 1) = some (k - r) := by
        rw [hw_eq, List.append_assoc]; exact nthIndex_append_left hnth_m1
      refine ⟨k - r + 1, ?_, by omega⟩
      rw [hy_eq, show m1.count .up = (m1.count .up - 1) + 1 by omega, oneIndexedPos?_succ, hnth_w]
      simp
  · change (w.take k).count .up < w.count .down at hxlt
    have hwd : w.count .down = (w.take k).count .up + m2.count .down := by
      have hsp := congrArg (List.count .down) hw_eq
      have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
      rw [List.count_append, List.count_append, hst, add_zero] at hsp
      conv_rhs at hsp =>
        rw [← motzkinStepToStar_down, count_map_motzkinStepToStar, count_map_motzkinStepToStar,
          ← hm1_bal, ← hx_eq]
      exact hsp
    have hm2_pos : 0 < m2.count .down := by clear * - hxlt hwd; omega
    rw [isMotzkinBallotList_iff] at hm2_b
    rcases hm2_b.2 with ⟨heq, hall⟩ | ⟨hle, hno, hdown⟩
    · have hmem : .down ∈ m2 := List.count_pos_iff.mp hm2_pos
      cases hall .down hmem
    · have hs' : s - 1 < m2.length := by omega
      have hget : m2[s - 1]'hs' = .down :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem, hdown])
      have htake_d : (m2.take (s - 1)).count .down = 0 :=
        List.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
          have hi' : i < s - 1 := by simp at hi; omega
          have hget' : m2[i]'(by omega) = .down := by simpa using heq
          exact hno i hi' (by rw [List.getElem?_eq_getElem (by omega), hget'])
      have hnth_m2 : nthIndex (fun c ↦ c == .down || c == .star)
          (m2.map motzkinStepToStar) 0 = some (s - 1) := by
        rw [nthIndex_eq_some_iff]
        refine ⟨by simp [hs'], by simp [hget], ?_⟩
        rw [← List.map_take, ← count_add_star .down (by decide),
          count_star_map_motzkinStepToStar, add_zero, ← motzkinStepToStar_down,
          count_map_motzkinStepToStar, htake_d]
      have hcnt1 : (m1.map motzkinStepToStar ++ [StarMotzkinStep.star]).countP
          (fun c : StarMotzkinStep ↦ c == .down || c == .star) = (w.take k).count .up + 1 := by
        have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
            (fun c ↦ c == .down || c == .star) = 1 := by decide
        rw [List.countP_append, countP_pd_map_motzkinStepToStar, hst, ← hm1_bal, ← hx_eq]
      have hnth_w := nthIndex_append_right (m1.map motzkinStepToStar ++ [.star])
        (m2.map motzkinStepToStar) hnth_m2
      rw [hcnt1, add_zero, ← hw_eq] at hnth_w
      refine ⟨k + s + 1, ?_, by omega⟩
      rw [show (w.take k).count .up + 2 = ((w.take k).count .up + 1) + 1 by omega,
        oneIndexedPos?_succ, hnth_w]
      simp [hm1_star_len]; omega
  · change (w.take k).count .up = w.count .down at hxeq
    have hwd : w.count .down = (w.take k).count .up + m2.count .down := by
      have hsp := congrArg (List.count .down) hw_eq
      have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
      rw [List.count_append, List.count_append, hst, add_zero] at hsp
      conv_rhs at hsp =>
        rw [← motzkinStepToStar_down, count_map_motzkinStepToStar, count_map_motzkinStepToStar,
          ← hm1_bal, ← hx_eq]
      exact hsp
    have hm2_0 : m2.count .down = 0 := by clear * - hxeq hwd; omega
    rw [isMotzkinBallotList_iff] at hm2_b
    rcases hm2_b.2 with ⟨heq, _⟩ | ⟨hle, _, hdown⟩
    · clear * - heq hk_lt hs; omega
    · have hmem : .down ∈ m2 := by
        have hs' : s - 1 < m2.length := by clear * - hm2_len hle hs; omega
        rw [List.getElem?_eq_getElem hs', Option.some.injEq] at hdown
        exact hdown ▸ List.getElem_mem hs'
      exact absurd (List.count_pos_iff.mpr hmem) (by omega)

private def rSHit2Fwd (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n)
    (D : { D : dyckSingleStar n r s // returnsCount D.1 = 2 }) :
    MotzkinBallotPath (n - 2) (r + s - 1) :=
  have hn1 : 1 ≤ n := by omega
  have hss := (isDyckSingleStar_iff n r s D.1.1).mp D.1.2
  let w := (starMotzkinOfDyck hn1 D.1.1).1
  have hlen_si : (starIndices w).length = 1 := by rw [starIndices_length, hss.2.1]
  let k := (starIndices w)[0]'(by rw [hlen_si]; exact Nat.zero_lt_one)
  have hk_eq : starIndices w = [k] := List.length_eq_one_iff.mp hlen_si |>.elim fun a ha ↦ by
    have : k = a := by simp [k, ha]
    simpa [this] using ha
  have hk_lt : k < w.length := (List.getElem?_eq_some_iff.mp
    ((mem_starIndices_iff w k).mp (by simp [hk_eq]))).1
  have hfb := rSHit2_fwd_ballots hn1 hr hs D.1 D.2 hk_lt hk_eq
  let m1 : { M : MotzkinListWord k // IsReverseMotzkinBallotList k r M.1 } :=
    ⟨⟨eraseStars (w.take k), hfb.1.1, hfb.1.2.1⟩, hfb.1.2.2⟩
  let m2 : { M : MotzkinListWord (n - 2 - k) // IsMotzkinBallotList (n - 2 - k) s M.1 } :=
    ⟨⟨eraseStars (w.drop (k + 1)), hfb.2.1.1, hfb.2.1.2.1⟩, hfb.2.1.2.2⟩
  (prPsEquiv (n - 2) r s hr hs (by omega)).symm
    ⟨⟨k, hfb.2.2⟩, (reverseMotzkinBallotEquiv k r hr).symm m1,
      (ballotPathEquivList (n - 2 - k) s).symm m2⟩

private def rSHit2InvWord (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n)
    (P : MotzkinBallotPath (n - 2) (r + s - 1)) : StarMotzkinWord (n - 1) :=
  let res := prPsEquiv (n - 2) r s hr hs (by omega) P
  let k := res.1.1
  have hadd : k + (s - 1) ≤ n - 2 := prPs_split_len_le hr hs (by omega) res.1.2 res.2.1 res.2.2
  have hk_len : k + 1 + (n - 2 - k) = n - 1 := by omega
  let m1 := reverseMotzkinBallotEquiv k r hr res.2.1
  let m2 := ballotPathEquivList (n - 2 - k) s res.2.2
  splitStarWord hk_len m1.1.2.1 m1.1.2.2 m2.1.2.1 m2.1.2.2

private def rSHit2Inv (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n)
    (P : MotzkinBallotPath (n - 2) (r + s - 1)) :
    { D : dyckSingleStar n r s // returnsCount D.1 = 2 } :=
  have hn1 : 1 ≤ n := by omega
  let res := prPsEquiv (n - 2) r s hr hs (by omega) P
  let k := res.1.1
  have hadd : k + (s - 1) ≤ n - 2 := prPs_split_len_le hr hs (by omega) res.1.2 res.2.1 res.2.2
  have hk_lt : k < n - 1 := by omega
  have hk_len : k + 1 + (n - 2 - k) = n - 1 := by omega
  let m1 := reverseMotzkinBallotEquiv k r hr res.2.1
  let m2 := ballotPathEquivList (n - 2 - k) s res.2.2
  have hspec := rSHit2_inv_spec hr hs hn hk_lt hk_len m1.1.2.1 m1.1.2.2 m1.2
    m2.1.2.1 m2.1.2.2 m2.2
  ⟨⟨dyckOfStarMotzkin hn1 (rSHit2InvWord n r s hr hs hn P), hspec.1⟩, hspec.2⟩

private lemma rSHit2Inv_starList (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n)
    (P : MotzkinBallotPath (n - 2) (r + s - 1)) :
    (starMotzkinOfDyck (by omega) (rSHit2Inv n r s hr hs hn P).1.1).1 =
      (reverseMotzkinList
        (List.ofFn (prPsEquiv (n - 2) r s hr hs (by omega) P).2.1.1.step)).map
          motzkinStepToStar ++
        [.star] ++
        (List.ofFn (prPsEquiv (n - 2) r s hr hs (by omega) P).2.2.1.step).map
          motzkinStepToStar := by
  change (starMotzkinOfDyck (by omega)
    (dyckOfStarMotzkin (by omega) (rSHit2InvWord n r s hr hs hn P))).1 = _
  rw [starMotzkinOfDyck_dyckOfStarMotzkin]
  dsimp only [rSHit2InvWord, splitStarWord]
  rw [reverseMotzkinBallotEquiv_apply_val, ballotPathEquivList_apply_val]

/-- Bijection between two-return single-star Dyck paths in $\mathcal{D}_n^{r,s}$ and Motzkin
ballot paths $\mathcal{T}_{n-2, r+s-1}$ for $r, s \ge 1$ and $n \ge r + s$. -/
def rSHit2Equiv (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n) :
    { D : dyckSingleStar n r s // returnsCount D.1 = 2 } ≃
      MotzkinBallotPath (n - 2) (r + s - 1) where
  toFun := rSHit2Fwd n r s hr hs hn
  invFun := rSHit2Inv n r s hr hs hn
  left_inv D := by
    have hn1 : 1 ≤ n := by omega
    apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck n hn1).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext
    rw [rSHit2Inv_starList]
    have hss := (isDyckSingleStar_iff n r s D.1.1).mp D.1.2
    set w := (starMotzkinOfDyck hn1 D.1.1).1
    have hstar : w.count .star = 1 := hss.2.1
    obtain ⟨k', _, hk_eq', _, hcs1, hcs2, hw_sp⟩ :=
      starIndices_eq_singleton_of_count_star_one hstar
    dsimp only [rSHit2Fwd]
    rw [(prPsEquiv (n - 2) r s hr hs (by omega)).apply_symm_apply]
    dsimp only
    rw [reverseMotzkinBallotEquiv_symm_steps, reverseMotzkinList_reverseMotzkinList,
      ballotPathEquivList_symm_steps]
    dsimp only
    have hk_eq : (starIndices w)[0]'(by rw [starIndices_length, hstar]; exact Nat.zero_lt_one) =
        k' := by
      simp [hk_eq']
    rw [hk_eq]
    obtain ⟨hm1_map, _⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs1
    obtain ⟨hm2_map, _⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs2
    rw [hm1_map, hm2_map, ← hw_sp]
  right_inv P := by
    have hn1 : 1 ≤ n := by omega
    let res := prPsEquiv (n - 2) r s hr hs (by omega) P
    let k := res.1.1
    let m1 := reverseMotzkinBallotEquiv k r hr res.2.1
    let m2 := ballotPathEquivList (n - 2 - k) s res.2.2
    let M := rSHit2InvWord n r s hr hs hn P
    let w := M.1
    have hsym : starMotzkinOfDyck hn1 (dyckOfStarMotzkin hn1 M) = M :=
      starMotzkinOfDyck_dyckOfStarMotzkin hn1 M
    have hsi : starIndices w = [k] := by
      have h1 := starIndices_append_singleton_star (count_star_map_motzkinStepToStar m1.1.1)
        (count_star_map_motzkinStepToStar m2.1.1)
      rw [List.length_map, m1.1.2.1] at h1; exact h1
    have htake_k : w.take k = m1.1.1.map motzkinStepToStar := by
      rw [show w = m1.1.1.map motzkinStepToStar ++ ([.star] ++ m2.1.1.map motzkinStepToStar) from
        List.append_assoc _ _ _, List.take_left' (by simp [m1.1.2.1])]
    have hdrop_k : w.drop (k + 1) = m2.1.1.map motzkinStepToStar := by
      rw [show w = (m1.1.1.map motzkinStepToStar ++ [.star]) ++ m2.1.1.map motzkinStepToStar from
        rfl, List.drop_left' (by simp [m1.1.2.1])]
    have hsi_out : starIndices (starMotzkinOfDyck hn1 (dyckOfStarMotzkin hn1 M)).1 = [k] := by
      rw [hsym]; exact hsi
    unfold rSHit2Fwd rSHit2Inv
    dsimp only
    set k_out := (starIndices (starMotzkinOfDyck hn1 (dyckOfStarMotzkin hn1 M)).1)[0]'(by
      rw [hsi_out]; simp)
    have hk_out : k_out = k := by
      simp [k_out, hsi_out]
    conv_rhs => rw [← (prPsEquiv (n - 2) r s hr hs (by omega)).symm_apply_apply P]
    congr 1
    refine sigma_ballot_eq hk_out ?_ ?_
    · dsimp only
      rw [reverseMotzkinBallotEquiv_symm_steps]; dsimp only
      have hsub : eraseStars ((starMotzkinOfDyck hn1 (dyckOfStarMotzkin hn1 M)).1.take k_out) =
          m1.1.1 := by
        rw [hsym]; change eraseStars (w.take k_out) = m1.1.1
        rw [hk_out, htake_k, eraseStars_map_motzkinStepToStar]
      rw [hsub]
      have hm1_val : m1.1.1 = reverseMotzkinList (List.ofFn res.2.1.1.step) :=
        reverseMotzkinBallotEquiv_apply_val k r hr res.2.1
      rw [hm1_val, reverseMotzkinList_reverseMotzkinList]
    · dsimp only
      rw [ballotPathEquivList_symm_steps]; dsimp only
      have hsub :
          eraseStars ((starMotzkinOfDyck hn1 (dyckOfStarMotzkin hn1 M)).1.drop (k_out + 1)) =
            m2.1.1 := by
        rw [hsym]; change eraseStars (w.drop (k_out + 1)) = m2.1.1
        rw [hk_out, hdrop_k, eraseStars_map_motzkinStepToStar]
      rw [hsub, ballotPathEquivList_apply_val]

theorem rSHit2Equiv_symm_starList {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n)
    (P : MotzkinBallotPath (n - 2) (r + s - 1)) :
    (starMotzkinOfDyck (by omega)
        ((rSHit2Equiv n r s hr hs hn).symm P).1.1).1 =
      (reverseMotzkinList (List.ofFn (prPsEquiv (n - 2) r s hr hs (by omega) P).2.1.1.step)).map
          motzkinStepToStar ++
        [.star] ++
        (List.ofFn (prPsEquiv (n - 2) r s hr hs (by omega) P).2.2.1.step).map
          motzkinStepToStar := by
  unfold rSHit2Equiv
  exact rSHit2Inv_starList n r s hr hs hn P

/-- For $r, s \ge 1$ and $n \ge r + s$, the number of two-return paths in $\mathcal{D}_n^{r,s}$
equals $T_{n-2, r+s-1}$. -/
theorem rSHit2 {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n) :
    Fintype.card { D : dyckSingleStar n r s // returnsCount D.1 = 2 } =
      motzkinBallot (n - 2) (r + s - 1) := by
  rw [Fintype.card_congr (rSHit2Equiv n r s hr hs hn), motzkinBallot_def]

/-- When $n < r + s$, there are no two-return paths in $\mathcal{D}_n^{r,s}$. -/
theorem rSHit2_lt {n r s : ℕ} (_hr : 1 ≤ r) (_hs : 1 ≤ s) (hn : n < r + s) :
    Fintype.card { D : dyckSingleStar n r s // returnsCount D.1 = 2 } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by have := (obsRS_bounds_of_singleStar D.1).1; omega⟩

/-- When $2 \le n < r + s$, the ballot number $T_{n-2, r+s-1}$ also vanishes. -/
theorem motzkinBallot_rSHit2_eq_zero {n r s : ℕ} (hn2 : 2 ≤ n) (_hr : 1 ≤ r) (_hs : 1 ≤ s)
    (hn : n < r + s) : motzkinBallot (n - 2) (r + s - 1) = 0 :=
  motzkinBallot_zero_of_lt (by omega) (by omega)

/-! ### Worked two-return example (`n = 15, r = 3, s = 4`) -/

private def expandBlocks : List (ℕ × ℕ) → List DyckStep
  | [] => []
  | (du, dd) :: bs => List.replicate du .U ++ List.replicate dd .D ++ expandBlocks bs

private lemma expandBlocks_eq_ofBlocks : ∀ bs : List (ℕ × ℕ), expandBlocks bs = ofBlocks bs
  | [] => by simp [expandBlocks]
  | (du, dd) :: bs => by simp [expandBlocks, ofBlocks_cons, expandBlocks_eq_ofBlocks bs]

private def mkDyck (n : ℕ) (bs : List (ℕ × ℕ))
    (hU : (expandBlocks bs).count .U = n) (hD : (expandBlocks bs).count .D = n)
    (hpre : ∀ k : Fin ((expandBlocks bs).length + 1),
      ((expandBlocks bs).take k.1).count .D ≤ ((expandBlocks bs).take k.1).count .U) :
    DyckPathN n :=
  ⟨⟨expandBlocks bs, by rw [hU, hD], fun k ↦ by
      by_cases hk : k ≤ (expandBlocks bs).length
      · exact hpre ⟨k, Nat.lt_succ_of_le hk⟩
      · rw [List.take_of_length_le (by omega), hU, hD]⟩,
    by change (expandBlocks bs).count .U = n; exact hU⟩

private lemma mkDyck_seqs (n : ℕ) (bs : List (ℕ × ℕ)) (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hU : (expandBlocks bs).count .U = n) (hD : (expandBlocks bs).count .D = n)
    (hpre : ∀ k : Fin ((expandBlocks bs).length + 1),
      ((expandBlocks bs).take k.1).count .D ≤ ((expandBlocks bs).take k.1).count .U) :
    ascentSeq (mkDyck n bs hU hD hpre).1 = prefixSums 0 (bs.map Prod.fst) ∧
    descentSeq (mkDyck n bs hU hD hpre).1 = prefixSums 0 (bs.map Prod.snd) := by
  have hto : (mkDyck n bs hU hD hpre).1.toList = ofBlocks bs := expandBlocks_eq_ofBlocks bs
  rw [ascentSeq_eq_prefixSums, descentSeq_eq_prefixSums, hto, dyckBlocks_ofBlocks bs hbs]
  exact ⟨rfl, rfl⟩

private def rStepVal (asc des : List ℕ) (k : ℕ) : ℕ :=
  let idx := asc.idxOf k
  if idx + 1 < asc.length then
    des.getD idx 0 - match idx with | 0 => 0 | m + 1 => des.getD m 0
  else 0

private def sStepVal (asc des : List ℕ) (k : ℕ) : ℕ :=
  let idx := des.idxOf k
  if idx + 1 < des.length then asc.getD (idx + 1) 0 - asc.getD idx 0 else 0

private lemma rStep_eq_if_sub {D : DyckWord} {i : ℕ} (hi : i + 1 < (ascentSeq D).length) :
    rStep D ((ascentSeq D)[i]'(Nat.lt_of_succ_lt hi)) =
      (descentSeq D)[i]'(by
          rw [← length_ascentSeq_eq_length_descentSeq]; exact Nat.lt_of_succ_lt hi) -
        if i = 0 then 0
        else (descentSeq D)[i - 1]'(by
          rw [← length_ascentSeq_eq_length_descentSeq]; omega) := by
  rw [rStep_eq_sub_of_mem_ascentSeq hi]
  cases i <;> simp

private lemma rStep_eq_rStepVal (D : DyckWord) (k : ℕ) :
    rStep D k = rStepVal (ascentSeq D) (descentSeq D) k := by
  dsimp only [rStepVal]; set idx := (ascentSeq D).idxOf k
  split_ifs with hlt
  · have hidx : idx < (ascentSeq D).length := Nat.lt_of_succ_lt hlt
    have hk_eq : (ascentSeq D)[idx]'hidx = k := by
      change (ascentSeq D)[(ascentSeq D).idxOf k]'hidx = k; exact List.getElem_idxOf hidx
    have hr := rStep_eq_if_sub hlt; rw [hk_eq] at hr; rw [hr]
    have hdes_len : idx < (descentSeq D).length := by
      rw [← length_ascentSeq_eq_length_descentSeq]; exact hidx
    have hget0 : (descentSeq D)[idx]'hdes_len = (descentSeq D).getD idx 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdes_len]
    rw [hget0]
    by_cases h0 : idx = 0
    · simp [h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hm_lt : m < (descentSeq D).length := by omega
      have hgetm : (descentSeq D)[idx - 1]'(by
          rw [← length_ascentSeq_eq_length_descentSeq]; omega) = (descentSeq D).getD m 0 := by
        have hid : idx - 1 = m := by omega
        simp [hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hgetm]; simp [hm]
  · by_cases hmem : k ∈ ascentSeq D
    · have hidx : idx < (ascentSeq D).length := List.idxOf_lt_length_iff.mpr hmem
      have hne : ascentSeq D ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hpos : 0 < D.semilength := by have := mem_ascentSeq_pos_le hmem; omega
      have hgl := List.getLast?_eq_some_getLast hne
      rw [List.getLast_eq_getElem hne] at hgl
      have hk_eq : k = D.semilength := by
        have h1 : (ascentSeq D)[idx]? = some k := by
          rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
        have h2 : (ascentSeq D)[(ascentSeq D).length - 1]? = some D.semilength := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact hgl.symm.trans (getLast?_ascentSeq hpos)
        rw [show idx = (ascentSeq D).length - 1 by omega] at h1
        exact Option.some.inj (h1.symm.trans h2)
      by_contra h0
      have := (rStep_pos_iff_mem_ascentSeq.mp (Nat.pos_of_ne_zero h0)).2; omega
    · exact rStep_eq_zero_of_not_mem_ascentSeq hmem

private lemma sStep_eq_sStepVal (D : DyckWord) (k : ℕ) :
    sStep D k = sStepVal (ascentSeq D) (descentSeq D) k := by
  dsimp only [sStepVal]; set idx := (descentSeq D).idxOf k
  split_ifs with hlt
  · have hidx : idx < (descentSeq D).length := Nat.lt_of_succ_lt hlt
    have hk_eq : (descentSeq D)[idx]'hidx = k := by
      change (descentSeq D)[(descentSeq D).idxOf k]'hidx = k; exact List.getElem_idxOf hidx
    have hs := sStep_eq_sub_of_mem_descentSeq hlt; rw [hk_eq] at hs; rw [hs]
    have hasc1 : idx + 1 < (ascentSeq D).length := by
      rw [length_ascentSeq_eq_length_descentSeq]; exact hlt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hasc1,
      List.getElem?_eq_getElem (Nat.lt_of_succ_lt hasc1)]
  · by_cases hmem : k ∈ descentSeq D
    · have hidx : idx < (descentSeq D).length := List.idxOf_lt_length_iff.mpr hmem
      have hne : descentSeq D ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hpos : 0 < D.semilength := by have := mem_descentSeq_pos_le hmem; omega
      have hgl := List.getLast?_eq_some_getLast hne
      rw [List.getLast_eq_getElem hne] at hgl
      have hk_eq : k = D.semilength := by
        have h1 : (descentSeq D)[idx]? = some k := by
          rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
        have h2 : (descentSeq D)[(descentSeq D).length - 1]? = some D.semilength := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact hgl.symm.trans (getLast?_descentSeq hpos)
        rw [show idx = (descentSeq D).length - 1 by omega] at h1
        exact Option.some.inj (h1.symm.trans h2)
      by_contra h0
      have := (sStep_pos_iff_mem_descentSeq.mp (Nat.pos_of_ne_zero h0)).2; omega
    · exact sStep_eq_zero_of_not_mem_descentSeq hmem

private lemma starMotzkinOfDyck_toList_eq {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    (starMotzkinOfDyck hn D).1 =
      (List.range (n - 1)).map fun j ↦
        if 0 < rStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) then
          (if 0 < sStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) then .star else .down)
        else (if 0 < sStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) then .up else .level) := by
  refine List.ext_getElem (by simp [(starMotzkinOfDyck hn D).2.1]) fun j hj1 _ ↦ ?_
  rw [starMotzkinOfDyck_getElem hn D j hj1, List.getElem_map, List.getElem_range,
    rStep_eq_rStepVal, sStep_eq_sStepVal]

/-- Verification of the semilength-$15$ two-return example (`r = 3`, `s = 4`):
`P = uhuhhdhhdudud` corresponds under `rSHit2Equiv` to
`M^* = ududuhd*uhhdhh` and `D = uuduudduuudduddduuuuduuudddddd`. -/
theorem example_RSHit2_n15 :
    ∃ (D : { D : dyckSingleStar 15 3 4 // returnsCount D.1 = 2 })
      (P : MotzkinBallotPath 13 6),
      List.ofFn P.1.step =
        [.up, .level, .up, .level, .level, .down, .level, .level, .down,
         .up, .down, .up, .down] ∧
      (starMotzkinOfDyck (by decide) D.1.1).1 =
        [.up, .down, .up, .down, .up, .level, .down, .star,
         .up, .level, .level, .down, .level, .level] ∧
      D.1.1.1.toList = ofBlocks [(2, 1), (2, 2), (3, 2), (1, 3), (4, 1), (3, 6)] ∧
      ascentSeq D.1.1.1 = [2, 4, 7, 8, 12, 15] ∧
      descentSeq D.1.1.1 = [1, 3, 5, 8, 9, 15] ∧
      rSHit2Equiv 15 3 4 (by decide) (by decide) (by decide) D = P ∧
      (rSHit2Equiv 15 3 4 (by decide) (by decide) (by decide)).symm P = D := by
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
  have hP : List.ofFn P.1.step =
      [.up, .level, .up, .level, .level, .down, .level, .level, .down,
       .up, .down, .up, .down] := by
    rw [prPsEquiv_symm_apply_steps, hPr, hPs]; decide
  let D := (rSHit2Equiv 15 3 4 (by decide) (by decide) (by decide)).symm P
  have hsplit : prPsEquiv 13 3 4 (by decide) (by decide) (by decide) P = ⟨⟨7, by decide⟩, Pr, Ps⟩ :=
    (prPsEquiv 13 3 4 (by decide) (by decide) (by decide)).apply_symm_apply _
  have hM : (starMotzkinOfDyck (by decide) D.1.1).1 =
      [.up, .down, .up, .down, .up, .level, .down, .star,
       .up, .level, .level, .down, .level, .level] := by
    rw [rSHit2Equiv_symm_starList, hsplit]
    dsimp only; rw [hPr, hPs]
    simp [reverseMotzkinList_def]
  let bs : List (ℕ × ℕ) := [(2, 1), (2, 2), (3, 2), (1, 3), (4, 1), (3, 6)]
  let D0 : DyckPathN 15 := mkDyck 15 bs (by decide) (by decide) (by decide)
  have ⟨hasc, hdes⟩ := mkDyck_seqs 15 bs (by decide) (by decide) (by decide) (by decide)
  have hasc' : ascentSeq D0.1 = [2, 4, 7, 8, 12, 15] := by simpa [bs] using hasc
  have hdes' : descentSeq D0.1 = [1, 3, 5, 8, 9, 15] := by simpa [bs] using hdes
  have hM0 : (starMotzkinOfDyck (by decide) D0).1 =
      [.up, .down, .up, .down, .up, .level, .down, .star,
       .up, .level, .level, .down, .level, .level] := by
    rw [starMotzkinOfDyck_toList_eq, hasc', hdes']; decide
  have hDeq : D.1.1 = D0 := by
    apply (starMotzkinEquivDyck 15 (by decide)).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    exact StarMotzkinWord.ext (hM.trans hM0.symm)
  refine ⟨D, P, hP, hM, ?_, ?_, ?_,
    (rSHit2Equiv 15 3 4 (by decide) (by decide) (by decide)).apply_symm_apply P, rfl⟩
  · rw [hDeq]; exact expandBlocks_eq_ofBlocks bs
  · rw [hDeq]; exact hasc'
  · rw [hDeq]; exact hdes'

end Papers.arxiv_2205_09686
